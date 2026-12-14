"""Generate Lean arithmetic inputs from the compressed anchored census."""
from pathlib import Path
import gzip,json
from fgt.patterns import summary
from fgt.census import digest,group_id
from fgt.characters import checker_table,verify

ROOT=Path("FiniteGroupTensorGeometry")
def load(n):
    return json.loads(gzip.decompress(Path(f"data/anchored-patterns-s{n}-v1.json.gz").read_bytes()))
def lean(x):
    if type(x) is int:return str(x)
    return "["+",".join(lean(y) for y in x)+"]"

def pattern_code():
    lines=["import FiniteGroupTensorGeometry.AnchoredPatternCertificate",
           "-- Generated from exact pattern census: ordered witnesses and summary rows.",
           "namespace FiniteGroupTensorGeometry.AnchoredPatternData",
           "open FiniteGroupTensorGeometry.AnchoredPatternCertificate",
           "set_option maxHeartbeats 0","set_option maxRecDepth 16384",""]
    for n in (5,6):
        d=load(n);s=summary(d);witnesses=[];stats=[]
        lines.append(f"-- canonical source digest: {digest(d)}")
        for r in d["patterns"]:
            if not r["states"]:
                stats.append(f"⟨0,{r['parity_obstructed']},0,0,[0,0,0,0],[0,0,0,0]⟩")
                continue
            p,c=r["pure"],r["coloured"]
            stats.append(f"⟨{r['states']},0,{p['category']},{c['category']},{lean(p['component_categories'])},{lean(c['component_categories'])}⟩")
            if c["category"]>p["category"]:
                raise ValueError("coloured-only positive witness would require a separate typed path checker")
            if p["category"]==0:continue
            t,u,r1,r2,word,q=r["pure_example"];b,a=r1;bb,z=r2
            selected=min(range(3),key=lambda k:b[k][2]) if p["category"]>=2 else 0
            name=f"w{n}_{len(witnesses)}";witnesses.append(name)
            lines.append("-- pattern "+str(r["pattern"]))
            lines.append(f"def {name} : Witness := ⟨{n},{lean(t)},{lean(u)},{lean(word)},{lean(q)},{lean(b)},{lean(bb)},{lean(a)},{lean(z)},{p['category']},{selected}⟩")
            lines.append(f"theorem accepted_{name} : witnessCheck {name} = true := by decide")
        lines.append(f"def witnesses{n} : List Witness := ["+",".join(witnesses)+"]")
        lines.append(f"theorem witness_count{n} : witnesses{n}.length = {len(witnesses)} := by decide")
        lines.append(f"def stats{n} : List Stat := ["+",\n".join(stats)+"]")
        pc=s["pure_pattern_categories"];cc=s["coloured_pattern_categories"]
        pp=s["pure_component_categories"];cp=s["coloured_component_categories"]
        lines.append(f"theorem summary{n} : stats{n}.length = {s['patterns']} ∧ parityCount stats{n} = {s['parity_obstructed']} ∧ classCount stats{n} = {s['nonempty']} ∧ stateCount stats{n} = {s['states']} ∧ (List.range 4).map (countPatterns stats{n} false) = {lean(pc)} ∧ (List.range 4).map (countPatterns stats{n} true) = {lean(cc)} ∧ componentCounts stats{n} false = {lean(pp)} ∧ componentCounts stats{n} true = {lean(cp)} := by decide")
        lines.append(f"#print axioms accepted_{witnesses[0]}")
        lines.append(f"#print axioms summary{n}")
    lines.append("end FiniteGroupTensorGeometry.AnchoredPatternData")
    return "\n".join(lines)+"\n"

def character_code():
    records={};cases={}
    for n in (5,6):
        d=load(n)
        for gid,r in sorted(d["characters"].items()):
            c=r["certificate"];h=frozenset(tuple(p) for cl in c["classes"] for p in cl)
            if group_id(h)!=gid or verify(h,c) is None:raise ValueError("unverified group profile")
            key=digest([c["order"],checker_table(h),c["blocks"]])
            records[key]=(c["order"],checker_table(h),c["blocks"])
            cases.setdefault(key,[]).append((n,gid))
    lines=["import FiniteGroupTensorGeometry.CharacterCertificate","-- Generated anchored group-class arithmetic records.",
           "namespace FiniteGroupTensorGeometry.AnchoredCharacterData","open FiniteGroupTensorGeometry.CharacterCertificate",
           "set_option maxHeartbeats 0","set_option maxRecDepth 8192",""]
    for i,key in enumerate(sorted(records)):
        order,tab,blocks=records[key];name=f"c{i}"
        lines.append("-- cases "+", ".join(f"S{n}:{gid}" for n,gid in cases[key]))
        lines.append(f"def {name} : Cert := ⟨{order},{lean(tab)},["+",".join(f"({d},{lean(e)})" for d,e in blocks)+"]⟩")
        tactic="decide" if order<=8 else "native_decide"
        lines.append(f"theorem accepted_{name} : valid {name} = true := by {tactic}")
        lines.append(f"#print axioms accepted_{name}")
    lines.append("end FiniteGroupTensorGeometry.AnchoredCharacterData")
    return "\n".join(lines)+"\n"

def pair_code():
    audits=json.loads(Path("data/anchored-conflict-audit-v1.json").read_text())
    lines=["import FiniteGroupTensorGeometry.AnchoredPatternCertificate",
      "-- Complete conflicting distinct profile-vector pair arithmetic (scope: committed census).",
      "namespace FiniteGroupTensorGeometry.AnchoredPairData",
      "open FiniteGroupTensorGeometry.AnchoredPatternCertificate",
      "set_option maxHeartbeats 0","set_option maxRecDepth 16384",""]
    for audit in audits:
        n=audit["n"]
        if audit["source_digest"]!=digest(load(n)):raise ValueError("audit source drift")
        for mode in ("pure","coloured"):
            pairs=[];counts=[0]*4
            for pat,r in sorted(audit["patterns"].items()):
                for _,b,p,q,k in r[mode]["evidence"]:
                    selected=min(range(3),key=lambda i:b[i][2])
                    pairs.append(f"⟨{lean(b)},{lean(p)},{lean(q)},{selected},{k}⟩")
                    counts[k]+=1
            name=f"pairs{n}_{mode}"
            lines.append(f"def {name} : List PairEvidence := ["+",\n".join(pairs)+"]")
            lines.append(f"theorem accepted_{name} : {name}.all pairCheck = true := by decide")
            lines.append(f"theorem count_{name} : (List.range 4).map (fun k => ({name}.filter fun r => r.kind==k).length) = {lean(counts)} := by decide")
            lines.append(f"#print axioms accepted_{name}")
            lines.append(f"#print axioms count_{name}")
    lines.append("end FiniteGroupTensorGeometry.AnchoredPairData")
    return "\n".join(lines)+"\n"

def main():
    import sys
    for name,code in (("AnchoredPatternData.lean",pattern_code),("AnchoredCharacterData.lean",character_code),("AnchoredPairData.lean",pair_code)):
        p=ROOT/name;s=code()
        if "--check" in sys.argv:
            if p.read_text()!=s:raise SystemExit("generated anchored data drift")
        else:p.write_text(s)

if __name__=="__main__":main()

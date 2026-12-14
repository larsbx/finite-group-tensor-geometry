"""Deterministic bindings from the separation JSON artifacts to Lean inputs."""
from pathlib import Path
import json

ROOT=Path("FiniteGroupTensorGeometry")
def lean(x):
    if type(x) is int:return str(x)
    return "["+",".join(lean(y) for y in x)+"]"

def load(n):return json.loads(Path(f"data/separation-s{n}-v1.json").read_text())
def small_blocks():
    lines=[]
    for n in (5,6):
        d=load(n)
        for k,row in enumerate(d["witness"]["endpoints"]):
            x=next(s for s in row["splits"] if s["cut"]==d["witness"]["cut"])
            c=d["characters"][x["intersection"]]["certificate"]
            name=f'h{n}'+('a' if k==0 else 'b')
            lines.append(f'-- literal intersection digest {x["intersection"]}')
            lines.append(f'def classes_{name} : List (List Perm) := {lean(c["classes"])}')
            lines.append(f'def blocks_{name} : List (Nat × V) := ['+','.join(f'({v},{lean(e)})' for v,e in c['blocks'])+']')
            lines.append(f'theorem bound_{name} : boundCheck {name} classes_{name} blocks_{name} = true := by decide')
    return "\n".join(lines)+"\n"
def orbit_code():
    lines=["import FiniteGroupTensorGeometry.SeparationOrbit",
          "-- Generated: literal ordered states, move words and conjugators.",
          "namespace FiniteGroupTensorGeometry.SeparationOrbit",
          "open FiniteGroupTensorGeometry.SeparationWitness",
          "set_option maxHeartbeats 0","set_option maxRecDepth 8192",""]
    for n in (5,6):
        d=load(n);g=d["graph"];fuel=max(len(path) for comp in g["components"] for _,path in comp)
        lines.extend([
            f"def states{n} : List T := ["+",\n".join(lean(x["tuple"]) for x in d["states"])+"]",
            f"def words{n} : Words := {lean(g['words'])}",
            f"def edges{n} : Edges := ["+",\n".join("["+",".join(f"({j},{lean(q)})" for j,q in row)+"]" for row in g["edges"])+"]",
            f"theorem valid_edges{n} : edgeCheck {n} states{n} words{n} edges{n} = true := by native_decide",
            f"theorem closed_graph{n} : graphCheck edges{n} words{n} {fuel} = true := by native_decide",
            f"theorem all_indices{n} (i : Nat) : i ∈ List.range edges{n}.length ↔ WordReach (graphStep edges{n}) 0 (List.range words{n}.length) i := graph_exact edges{n} words{n} {fuel} closed_graph{n} i"])
        for k,row in enumerate(d["witness"]["endpoints"]):
            x="seed" if k==0 else "end"
            lines.append(f"theorem witness_{x}{n} : conj {lean(row['conjugator'])} {x}{n} = states{n}[{row['normalized_index']}]?.getD [] := by decide")
        lines.append(f"theorem count{n} : edges{n}.length = {len(d['states'])} := by decide")
        lines.extend([f"#print axioms valid_edges{n}",f"#print axioms all_indices{n}",f"#print axioms witness_seed{n}",f"#print axioms witness_end{n}"])
    lines.append("end FiniteGroupTensorGeometry.SeparationOrbit")
    return "\n".join(lines)+"\n"

def profile_code():
    from fgt.census import digest,group_id
    from fgt.characters import checker_table,verify
    rows={}; cases={}; lookup={}
    for n in (5,6):
        d=load(n)
        for gid,record in sorted(d["characters"].items()):
            c=record["certificate"]
            h=frozenset(tuple(p) for cl in c["classes"] for p in cl)
            if group_id(h)!=gid or verify(h,c) is None:raise ValueError("unverified profile input")
            key=digest([c["order"],checker_table(h),c["blocks"]])
            rows[key]=(c["order"],checker_table(h),c["blocks"])
            cases.setdefault(key,[]).append((n,gid))
            lookup[(n,gid)]=key
    lines=["import FiniteGroupTensorGeometry.CharacterCertificate",
           "-- Source-bound arithmetic records and all cut-budget/degree profiles.",
           "namespace FiniteGroupTensorGeometry.SeparationCharacterData",
           "open FiniteGroupTensorGeometry.CharacterCertificate",
           "set_option maxHeartbeats 0","set_option maxRecDepth 8192",""]
    names={}
    for i,key in enumerate(sorted(rows)):
        order,tab,blocks=rows[key];name=f"c{i}";names[key]=name
        lines.append("-- cases "+", ".join(f"S{n}:{gid}" for n,gid in cases[key]))
        lines.append(f"def {name} : Cert := ⟨{order},{lean(tab)},["+",".join(f"({d},{lean(e)})" for d,e in blocks)+"]⟩")
        tactic="decide" if order<=8 else "native_decide"
        lines.append(f"theorem accepted_{name} : valid {name} = true := by {tactic}")
        lines.append(f"#print axioms accepted_{name}")
    lines.extend(["abbrev Row := List (List Nat) × List (List Nat)",
      "def collisionKeys (rows : List Row) : List (List (List Nat)) :=",
      "  ((rows.map Prod.fst).eraseDups).filter fun k =>",
      "    (((rows.filter fun r => r.1 == k).map Prod.snd).eraseDups.length > 1)"])
    for n in (5,6):
        d=load(n)
        seq=[]
        for row in d["states"]:
            budget=lean([x["orders"] for x in row["splits"]])
            profiles="["+",".join("degreeList "+names[lookup[(n,x["intersection"])]] for x in row["splits"])+"]"
            seq.append(f"({budget},{profiles})")
        lines.append(f"def rows{n} : List Row := ["+",\n".join(seq)+"]")
        lines.append(f"theorem exactly_one_budget_collision{n} : (collisionKeys rows{n}).length = 1 := by decide")
        lines.append(f"#print axioms exactly_one_budget_collision{n}")
    lines.append("end FiniteGroupTensorGeometry.SeparationCharacterData")
    return "\n".join(lines)+"\n"

def check():
    text=(ROOT/"SeparationWitness.lean").read_text()
    marker="-- BEGIN GENERATED SMALL CHARACTER CERTIFICATES\n"
    end="-- END GENERATED SMALL CHARACTER CERTIFICATES"
    if marker+small_blocks()+end not in text:raise ValueError("small class data drift")
    for n in (5,6):
        d=load(n)
        for k,row in enumerate(d["witness"]["endpoints"]):
            name=("seed" if k==0 else "end")+str(n)
            if f"def {name} : T := {lean(row['tuple'])}" not in text:raise ValueError("literal seed drift")
    if (ROOT/"SeparationOrbitData.lean").read_text()!=orbit_code():raise ValueError("orbit data drift")
    if (ROOT/"SeparationCharacterData.lean").read_text()!=profile_code():raise ValueError("profile data drift")

if __name__=="__main__":
    import sys
    if "--check" in sys.argv:check()
    else:
        (ROOT/"SeparationOrbitData.lean").write_text(orbit_code())
        (ROOT/"SeparationCharacterData.lean").write_text(profile_code())
        check()

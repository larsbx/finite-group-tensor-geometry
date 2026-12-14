"""Generate the dependency-light Lean class-table arithmetic replay from committed data."""
from pathlib import Path
import json
from fgt.census import digest,group_id
from fgt.characters import checker_table,verify

def code():
    rows={}
    cases={}
    for n in (5,6):
        data=json.loads(Path(f"data/nielsen-s{n}-v1.json").read_text())
        for gid,record in sorted(data["characters"].items()):
            c=record["certificate"]
            group=frozenset(tuple(p) for cl in c["classes"] for p in cl)
            if group_id(group)!=gid or verify(group,c) is None: raise ValueError("invalid source")
            key=digest([c["order"],checker_table(group),c["blocks"]])
            rows[key]=(c["order"],checker_table(group),c["blocks"])
            cases.setdefault(key,[]).append((n,gid))
    lines=["import FiniteGroupTensorGeometry.CharacterCertificate",
           "", "-- Generated from data/nielsen-s{5,6}-v1.json; do not edit.",
           "namespace FiniteGroupTensorGeometry.CharacterData",
           "open FiniteGroupTensorGeometry.CharacterCertificate",
           "set_option maxHeartbeats 0","set_option maxRecDepth 4096",""]
    names=[]
    for i,key in enumerate(sorted(rows)):
        order,tab,blocks=rows[key]; name=f"c{i}"; names.append(name)
        lines.append("-- cases "+", ".join(f"S{n}:{gid}" for n,gid in cases[key]))
        def lean(x):
            if type(x) is int:return str(x)
            return "["+",".join(lean(y) for y in x)+"]"
        lines.append(f"def {name} : Cert := ⟨{order}, {lean(tab)}, ["+
                     ",".join(f"({d},{lean(e)})" for d,e in blocks)+"]⟩")
        tactic="decide" if order<=8 else "native_decide"
        lines.append(f"theorem check_{name} : valid {name} = true := by {tactic}")
        lines.append(f"#print axioms check_{name}")
    lines.append("def allCases : List Cert := ["+",".join(names)+"]")
    lines.append("theorem no_same_order_separation : sameOrderUnique allCases = true := by decide")
    lines.append("end FiniteGroupTensorGeometry.CharacterData")
    lines.append("#print axioms FiniteGroupTensorGeometry.CharacterData.no_same_order_separation")
    return "\n".join(lines)+"\n"

if __name__=="__main__":
    import sys
    p=Path("FiniteGroupTensorGeometry/CharacterData.lean")
    s=code()
    if "--check" in sys.argv:
        if p.read_text()!=s: raise SystemExit("generated Lean data drift")
    else:p.write_text(s)

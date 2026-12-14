import unittest
from fgt.patterns import (census,summary,tail_dominates,collision_kind,
    canonical_json,digest,exact_pattern_tree)
from fgt.lean_pattern_data import load,pattern_code,character_code,pair_code,ROOT
from fgt.pattern_audit import counts
import json
from pathlib import Path

class Patterns(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data={n:load(n) for n in (5,6)}
    def test_tail_criterion_controls(self):
        self.assertTrue(tail_dominates([1,1,2],[1]*6))
        self.assertTrue(tail_dominates([1,1,1,1,2],[1]*8))
        self.assertFalse(tail_dominates([1]*6,[1,1,2]))
        self.assertFalse(tail_dominates([1,1,2],[1,1,2]))
        # Synthetic degree lists of equal squared mass 16 with crossing tails.
        a=[1]*7+[3];b=[1]*4+[2]*3
        self.assertEqual(sum(d*d for d in a),sum(d*d for d in b))
        self.assertFalse(tail_dominates(a,b));self.assertFalse(tail_dominates(b,a))
        p=((1,1,2),(1,)*60,(1,)*120);q=((1,)*6,p[1],p[2])
        self.assertEqual(collision_kind(((6,120,6,120),(60,120,60,120),(120,120,120,120)),p,q),3)
        # Unique minimum, but cubic upper guard is not certified.
        p2=((1,1,2),(1,)*8,(1,)*10);q2=((1,)*6,p2[1],p2[2])
        self.assertEqual(collision_kind(((6,6,6,6),(8,8,8,8),(10,10,10,10)),p2,q2),2)
        # Cubic gap is an equality; direct tail guard is strict.
        p4=((1,1,2),(1,1,2,2),(1,)*120);q4=((1,)*6,p4[1],p4[2])
        self.assertEqual(collision_kind(((6,6,6,6),(10,10,10,10),(120,120,120,120)),p4,q4),3)
        p3=((1,1,2),(1,)*2,(1,)*10);q3=((1,)*6,p3[1],p3[2])
        self.assertEqual(collision_kind(((6,6,6,6),(2,2,2,2),(10,10,10,10)),p3,q3),1)
    def test_scope_counts_and_original_n5(self):
        exp={5:(216,108,81,2070,[69,6,0,6],[99,6,0,6],[99,6,0,6],"8ca4c2a174d33b6db585a6d654138458b7bd94b86663c424d57a3e4cd1a38ff0"),
             6:(1000,500,474,82548,[423,0,0,51],[548,0,0,57],[539,0,0,57],"df76e0e6ee8e848900fbe9732e6c18ed4b32a1e849409288a66282865a2848ce")}
        for n,d in self.data.items():
            s=summary(d);count,par,nonempty,states,c,pc,cc,h=exp[n]
            self.assertEqual((s["patterns"],s["parity_obstructed"],s["nonempty"],s["states"]),(count,par,nonempty,states))
            self.assertEqual(s["pure_pattern_categories"],c)
            self.assertEqual(s["coloured_pattern_categories"],c)
            self.assertEqual(s["pure_component_categories"],pc)
            self.assertEqual(s["coloured_component_categories"],cc)
            self.assertEqual(digest(d),h)
            T=(1,)*(n-2)+(2,)
            r=next(r for r in d["patterns"] if tuple(map(tuple,r["pattern"]))==(T,(n,),(n,),T))
            self.assertEqual(r["states"],10 if n==5 else 12)
            self.assertEqual(r["pure"]["category"],0)
    def test_independent_small_replay(self):
        d=self.data[5]
        self.assertEqual(canonical_json(census(5,d["characters"])),canonical_json(d))
    def test_exact_scope_controls(self):
        self.assertTrue(exact_pattern_tree({"witness":None,"witness_word":None}))
        self.assertFalse(exact_pattern_tree({"states":True}))
        self.assertFalse(exact_pattern_tree({"states":1.0}))
        self.assertFalse(exact_pattern_tree({"states":None}))
    def test_generated_lean_bindings(self):
        self.assertEqual((ROOT/"AnchoredPatternData.lean").read_text(),pattern_code())
        self.assertEqual((ROOT/"AnchoredCharacterData.lean").read_text(),character_code())
        self.assertEqual((ROOT/"AnchoredPairData.lean").read_text(),pair_code())
    def test_pair_audit(self):
        a=json.loads(Path("data/anchored-conflict-audit-v1.json").read_text())
        for d,expected in zip(a,([0,6,0,6],[0,6,0,97])):
            self.assertEqual(d["source_digest"],digest(self.data[d["n"]]))
            for mode,v in counts(d).items():
                self.assertEqual(v["pairs"],expected)
                self.assertEqual(v["secondary_same_unique_abelian_min"]+v["secondary_same_unique_s3_min_gap8"],6)
                self.assertEqual(v["uniform_tail_guard"],expected[3])
                self.assertEqual(v["uniform_cubic_only"],0)

if __name__=="__main__":unittest.main()

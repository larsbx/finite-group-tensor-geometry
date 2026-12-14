import unittest, json, copy
from pathlib import Path
from fgt.census import replay,digest,group_id
from fgt.characters import verify
from fgt.lean_character_data import code

class Census(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data={n:json.loads(Path(f"data/nielsen-s{n}-v1.json").read_text()) for n in (5,6)}
    def test_s5_s6_complete(self):
        expected={5:(10,60,12,"c6deb8a182b6588a0898e6069b9c728a59cf75c87bbdecd33b0369d9f0783045"),
                  6:(12,72,45,"dacf70675c5b448de6982dfef72caf8671be5d4470553b541d86662cba3c478e")}
        for n,d in self.data.items():
            r=replay(d); a,b,c,h=expected[n]
            self.assertEqual((r["ordered_classes"],r["full_classes"],r["literal_intersections"]),(a,b,c))
            self.assertEqual(r["component_sizes"],{"ordered_pure":[a],"ordered_colored":[a],"full":[b]})
            self.assertTrue(all(len(v)==1 for v in r["profiles_by_order"].values()))
            self.assertEqual(digest(d),h)
    def test_certificate_forgery(self):
        cert=next(record["certificate"] for record in self.data[6]["characters"].values() if record["certificate"]["order"]==72)
        group=frozenset(tuple(p) for c in cert["classes"] for p in c)
        self.assertIsNotNone(verify(group,cert))
        controls=[]
        c=copy.deepcopy(cert);c["blocks"].pop();controls.append(c)
        c=copy.deepcopy(cert);c["blocks"][1]=c["blocks"][0];controls.append(c)
        # Keep sum squares and trace coefficient, alter another central coordinate.
        c=copy.deepcopy(cert);c["blocks"][0][1][1]=(c["blocks"][0][1][1]+1)%1021;controls.append(c)
        c=copy.deepcopy(cert);c["p"]=1019;controls.append(c)
        c=copy.deepcopy(cert);c["classes"][0],c["classes"][1]=c["classes"][1],c["classes"][0];controls.append(c)
        for c in controls:self.assertIsNone(verify(group,c))
    def test_census_scope_and_exactness(self):
        d=copy.deepcopy(self.data[5]); d["states"].pop()
        with self.assertRaises(ValueError):replay(d)
        d=copy.deepcopy(self.data[5]); d["states"][0]["splits"][0]["orders"][0]=1.0
        with self.assertRaises(ValueError):replay(d)
    def test_generated_lean_binding(self):
        self.assertEqual(Path("FiniteGroupTensorGeometry/CharacterData.lean").read_text(),code())

if __name__=="__main__": unittest.main()

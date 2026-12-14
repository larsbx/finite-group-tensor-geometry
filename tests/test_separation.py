import unittest,json,copy
from pathlib import Path
from fgt.separation import replay_orbit
from fgt.census import digest
from fgt.lean_separation_data import check

class Separation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data={n:json.loads(Path(f"data/separation-s{n}-v1.json").read_text()) for n in (5,6)}
    def test_complete_and_separating(self):
        expected={5:(15,13,[7,10],[60,6,120],"7d3b64d9f61bf374c0b05042dc3843ba745bcc9e72f1707512cf6e4053f61220"),
                  6:(75,52,[40,41],[72,120,8],"9d5a75b04fed04ab0809ebd1e50914075f7468523cb93dfd1e061944f2e0665a")}
        for n,data in self.data.items():
            r=replay_orbit(data);count,groups,ix,sizes,sha=expected[n]
            self.assertEqual(r["component_sizes"],[count])
            self.assertEqual((r["ordered_classes"],r["literal_intersections"]),(count,groups))
            self.assertEqual(r["witness_indices"],ix)
            self.assertEqual(r["orders"],sizes)
            self.assertEqual(r["budget_collisions"],1)
            self.assertEqual(digest(data),sha)
            self.assertEqual(sum(x*x for x in r["degrees_before"]),sum(x*x for x in r["degrees_after"]))
            self.assertGreater(sum(x**3 for x in r["degrees_before"]),sum(x**3 for x in r["degrees_after"]))
    def test_adversarial_witnesses(self):
        d=copy.deepcopy(self.data[5]);d["witness"]["path"]=[0]
        with self.assertRaises(ValueError): replay_orbit(d)
        d=copy.deepcopy(self.data[5]);d["witness"]["cut"]=[0,1]
        with self.assertRaises(ValueError): replay_orbit(d)
        d=copy.deepcopy(self.data[5]);r=d["witness"]["endpoints"][1]
        r["normal_form_generators"][0]=[0,1,2,3,4]
        with self.assertRaises(ValueError): replay_orbit(d)
        d=copy.deepcopy(self.data[5]);d["witness"]["endpoints"][1]["splits"][1]["intersection"]=d["witness"]["endpoints"][0]["splits"][1]["intersection"]
        with self.assertRaises(ValueError): replay_orbit(d)
        d=copy.deepcopy(self.data[5]);d["graph"]["edges"][0][0][0]=(d["graph"]["edges"][0][0][0]+1)%15
        with self.assertRaises(ValueError): replay_orbit(d)
        d=copy.deepcopy(self.data[5]);d["states"].pop()
        with self.assertRaises(ValueError): replay_orbit(d)
    def test_generated_witness_and_graph_binding(self):
        check()

if __name__=="__main__":unittest.main()

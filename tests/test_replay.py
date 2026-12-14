import unittest
from fgt.profile import profile, multiply, moment
from fgt.groups import subgroups, replay, balanced_intersections, subgroup, mul
from fgt.orbit import produce, verify, move
from collections import Counter

class Profile(unittest.TestCase):
    def test_degree_controls(self):
        a = profile([1]*6,6)
        b = profile([1,1,2],6)
        self.assertNotEqual(a,b)
        self.assertEqual(moment(a,0),moment(b,0))
        self.assertEqual(moment(b,1),10)
        self.assertEqual(moment(b,2),18)
        # D8 and Q8 deliberately collide.
        self.assertEqual(profile([1,1,1,1,2],8),{():4,((2,1),):4})
        self.assertEqual(profile([1,1,2,3,3],24),{():2,((2,1),):4,((3,1),):18})
    def test_product(self):
        a,b=[1,1,2],[1,1,2,3,3]
        p,q=profile(a,6),profile(b,24)
        self.assertEqual(multiply(p,q),profile([x*y for x in a for y in b],144))
        for k in range(5):
            self.assertEqual(moment(multiply(p,q),k),moment(p,k)*moment(q,k))
    def test_malformed(self):
        for ds,n in [([0],1),([-2],4),([2],3),([True],1),([],1)]:
            with self.assertRaises(ValueError):
                profile(ds,n)

class Intersection(unittest.TestCase):
    def test_s4_all_ordered_pairs(self):
        groups=subgroups(4)
        self.assertEqual(len(groups),30)
        for a in groups:
            for b in groups:
                h,ab=replay(a,b)
                self.assertEqual(len(a)*len(b),ab*h)
    def test_balanced_cuts(self):
        a=(1,0,2)
        b=(0,2,1)
        cuts=list(balanced_intersections([a,b,a,b]))
        self.assertEqual(len(cuts),3)
        self.assertEqual(sorted(len(h) for _,h in cuts),[1,6,6])

    def test_hurwitz_noninvariance(self):
        # All four entries are transpositions, product is 1, and each tuple generates S3.
        a,b=(0,2,1),(1,0,2)
        t=[a,b,b,a]
        u=[b,mul(mul(b,a),b),b,a]  # (a,b) -> (b,b^-1 a b)
        for tup in (t,u):
            self.assertEqual(mul(mul(mul(*tup[:2]),tup[2]),tup[3]),(0,1,2))
            self.assertEqual(len(subgroup(tup,3)),6)
            for g in tup:
                self.assertEqual(mul(g,g),(0,1,2))
                self.assertNotEqual(g,(0,1,2))
        self.assertEqual(sorted(len(h) for _,h in balanced_intersections(t)),[1,6,6])
        self.assertEqual(sorted(len(h) for _,h in balanced_intersections(u)),[2,6,6])

    def test_hurwitz_orbit_closure_and_adversaries(self):
        a,b=(0,2,1),(1,0,2)
        seed=(a,b,b,a)
        status,cert=produce(seed,24)
        self.assertEqual(status,"candidate")
        self.assertEqual(len(cert),24)
        self.assertTrue(verify(seed,cert))
        hist=Counter(tuple(sorted(len(h) for _,h in balanced_intersections(t))) for t in cert)
        self.assertEqual(hist,{(1,6,6):12,(2,6,6):12})
        for t in cert:
            for m in range(6):
                self.assertEqual(move(move(t,m),m^1),t)
        status,partial=produce(seed,23)
        self.assertEqual(status,"inconclusive")
        self.assertFalse(verify(seed,partial))
        t=next(t for t in cert if t != seed)
        forged=cert.copy(); forged[t]=()
        self.assertFalse(verify(seed,forged))
        self.assertFalse(verify(seed,{t:p for t,p in cert.items() if t != seed}))

if __name__=="__main__":
    unittest.main()

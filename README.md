# Finite Group Tensor Geometry

Exact finite coupling profiles for subgroup intersections in Nielsen tuples.

For A,B subgroups with H=A∩B, multiplication fibers have size |H|.
Selecting left and right coset representatives gives three bijections and
the multiplication tensor splits into two independent wires and the
group-algebra multiplication tensor of H. Over a split semisimple field the
character degrees d of H refine the scalar |H| into a polynomial
`D_H(X) = sum_d d² product_p X_p^v_p(d)`, counted with multiplicity.

See [novelty and boundaries](docs/novelty-and-boundaries.md) for the established
representation zeta/Bohr-lift precedents, source links, proof argument and
spectral normalization. We claim no novelty for those classical ingredients.

## Native evidence

- `FiniteCore.lean`: checked list-degree moment product laws, with separate axiom report.
- `HurwitzS3.lean`: concrete finite move witness; see verification record.
- `research/candidate/Profile.lean`, `research/candidate/Intersection.lean`: candidate Mathlib-level proof modules;
  they must compile before promotion.
- `tests/test_replay.py`: independent enumeration of 30 subgroups of S4 and all
  900 ordered pairs, checking every product coordinate and fiber. Also
  integer profile controls, malformed degree input and a Hurwitz counterexample.
- `fgt/fmk.py`: optional source-pinned finite-math-kernels codec adapter, not yet run
  with its Mojo extension. The independent replay needs no external packages.

The Hurwitz counterexample is substantive: the balanced-cut intersection
orders of the product-one generating transposition tuple (a,b,b,a) of S3
change from {1,6,6} to {2,6,6} after one elementary Hurwitz move.
A tuple profile cannot be labeled a braid-orbit invariant.

## Reproduce

```sh
python3 -m unittest discover -s tests -v
lean FiniteGroupTensorGeometry/FiniteCore.lean
lean FiniteGroupTensorGeometry/HurwitzS3.lean
lake build
```

Lean is pinned to v4.34.0-rc2. The separate Mathlib candidate lane is pinned to
4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09.

[Research gates](docs/next-obligations.md) separate proof, finite replay,
imported representation theorems and outstanding producer/consumer bindings.

### First complete orbit certificate

The S3 witness has a complete 24-state Hurwitz orbit, certified in Lean by
paths and closure under both directions of each generator. There are 12
states with cut orders (1,6,6) and 12 with (2,6,6). The Python checker fails
closed on incomplete or forged orbit certificates.

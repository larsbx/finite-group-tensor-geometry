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
- `Profile.lean`, `Intersection.lean`: candidate Mathlib-level proof modules;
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
lake update
lake exe cache get
lake build
```

Lean is pinned to v4.34.0-rc2 with Mathlib at
4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09.

[Research gates](docs/next-obligations.md) separate proof, finite replay,
imported representation theorems and outstanding producer/consumer bindings.

### First complete orbit certificate

The S3 witness has a complete 24-state Hurwitz orbit, certified in Lean by
paths and closure under both directions of each generator. There are 12
states with cut orders (1,6,6) and 12 with (2,6,6). The Python checker fails
closed on incomplete or forged orbit certificates.

### N5 testbed extension

[Exact S5/S6 Nielsen census](docs/nielsen-s5-s6.md): 10 and 12 ordered
inner classes respectively; 60 and 72 classes in the enlarged type spaces.
All 396 balanced cuts carry independently checked group-intersection and
ordinary character-degree evidence from finite central idempotents.
Within these specific testbeds, intersection order already determines the
degree profile. This is a scoped negative result, not a general claim.
Reproduce with `python -m fgt.census`.

### Strict refinement beyond intersection cardinality

[Equal-budget separating witnesses](docs/equal-budget-separation.md):
two complete ordered pure-braid components (15 classes in S5; 75 in S6)
contain a single full-budget collision pattern each. A pure move changes
the unique minimum intersection from S3 to C6 or D8 to C4 × C2 while
preserving all three cut order/index budgets. All 270 cuts independently
replay. The formal degree profile, and the unweighted spectral minimum
when a spectral perimeter above 2 is available, distinguish the witnesses.

### General criterion and complete long-cycle anchored classification

[Anchored pattern classification](docs/anchored-pattern-classification.md):
finite Abel summation proves strict tail dominance, and cut-order and
pairwise tail guards certify stability of the minimizing cut. The complete
anchored family in S5/S6 contains 1,216 ordered patterns, 84,618 inner
classes and 253,854 cuts. Exactly 57 patterns admit a uniform minimum
separation witness; six more have profile-only conflicts. All tied-budget
distinct profile-vector pairs in the declared scope have separate audit
records and conditional spectral interpretation.

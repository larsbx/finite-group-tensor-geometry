# Verification evidence, 2026-12-14

Local Lean version: 4.34.0-rc2 (6a10ac8c22beadecabdbb0919c2b50214762f91d).

```
lean FiniteGroupTensorGeometry/FiniteCore.lean
'FiniteGroupTensorGeometry.moment_append' depends on axioms: [propext]
'FiniteGroupTensorGeometry.moment_scale' depends on axioms: [propext]
'FiniteGroupTensorGeometry.moment_product' depends on axioms: [propext]

lean FiniteGroupTensorGeometry/HurwitzS3.lean
'FiniteGroupTensorGeometry.HurwitzS3.cut_change' depends on axioms: [propext]
'FiniteGroupTensorGeometry.HurwitzS3.closure_controls' depends on axioms: [propext]
```

Both commands exited 0. The witness computes all listed closure fixed points;
the general group-theoretic correspondence of the list closure algorithm
is not a separate Lean theorem.

```
python3 -m unittest discover -s tests -v
test_balanced_cuts ... ok
test_hurwitz_noninvariance ... ok
test_s4_all_ordered_pairs ... ok
test_degree_controls ... ok
test_malformed ... ok
test_product ... ok
Ran 6 tests
OK
```

The enumerated replay checks the support identity and each matching fiber,
not an abstract tensor API. Mathlib candidate checks did not return a
successful result within the initial local time budget. No claim of full
arbitrary-group Lean closure or verified source-to-native-code refinement.
Hosted CI has not yet been observed.

## Follow-up: orbit closure

The dependency-light Lean orbit checker proves that a finite carrier is
exactly the set reachable along the listed moves when the source is present,
every listed path reaches its claimed state, and the carrier is closed.
Instantiated in HurwitzS3.lean for all six moves (three generators and their
inverses). Local exact-head replay:

```
'FiniteGroupTensorGeometry.Orbit.certificate_exact' depends on axioms: [propext, Quot.sound]
'FiniteGroupTensorGeometry.HurwitzS3.orbit_exact' depends on axioms: [propext, Quot.sound]
'FiniteGroupTensorGeometry.HurwitzS3.orbit_cut_classes' depends on axioms: [propext]
```

The independent Python replay returns a 24-state orbit, split 12/12 into
balanced-cut order multisets (1,6,6) and (2,6,6), and seven tests pass.
The cap-23 incomplete orbit, altered path, and omitted state are rejected.

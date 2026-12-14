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

## N5 S5/S6 certificate replay (2026-12-14)

Exact scope: 10 and 12 ordered inner classes; 60 and 72 enlarged classes;
396 enlarged cuts, 57 literal intersection certificates, 14 deduplicated
class-table arithmetic records. Both independently enumerated graphs and
all cut/profile records replay. Canonical JSON digests (without newline):

- S5: c6deb8a182b6588a0898e6069b9c728a59cf75c87bbdecd33b0369d9f0783045
- S6: dacf70675c5b448de6982dfef72caf8671be5d4470553b541d86662cba3c478e

All eleven Python tests passed, including source-binding, omitted state,
non-exact value and altered idempotent with unchanged degree/trace controls.

Lean 4.34.0-rc2:

- CharacterCertificate.lean exited 0: trace_lift uses propext; field_constants
  reports no axioms.
- CharacterData.lean exited 0: all 14 records accepted. Seven lower-order
  cases c0,c2,c4,c6,c9,c10,c11 use kernel `decide` (propext); seven cases
  c1,c3,c5,c7,c8,c12,c13 use `native_decide` and report their generated native
  decision axiom in addition to propext. This is compiled execution evidence,
  not a kernel-only reduction. The initial fully kernel-reduced aggregate
  replay exceeded the local time budget, including after optimization.
- The finite theorem no_same_order_separation reports no axioms. It checks
  the degree data, not an unrestricted representation-theory claim.

The class table is regenerated from literal group data and compared in the
Python acceptance lane. The proof that ordinary central idempotents reduce
bijectively to the certified family is an explicit mathematical argument
using the classical imported formula (docs/nielsen-s5-s6.md); its native
Lean group-algebra formalization remains open.

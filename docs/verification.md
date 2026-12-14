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

## Strict-separation witnesses and complete typed ordered carriers

Two independently enumerated ordered inner-class spaces (15 classes in S5,
75 in S6) each form a single pure-braid component, with 270 balanced cuts and
65 literal intersection records including noncanonical witness endpoints.
Both witnesses are in one declared ordered component, and all three cut
budgets coincide. The minimum intersection is unique and changes from
S3 to C6 (order 6) or D8 to C4 × C2 (order 8).

Canonical JSON digests:
- separation-s5-v1: 7d3b64d9f61bf374c0b05042dc3843ba745bcc9e72f1707512cf6e4053f61220
- separation-s6-v1: 9d5a75b04fed04ab0809ebd1e50914075f7468523cb93dfd1e061944f2e0665a

All 14 Python tests passed, including altered path, incorrect cut, forged
small-group normal form, substituted same-order intersection, altered
adjacency and omitted state. Generated Lean source binding replay passed.

Local Lean 4.34.0-rc2 (pinned toolchain):
- SeparationWitness.lean exit 0. reach_exact uses propext, Quot.sound;
  pure_paths, small_normal_forms, and all four bound_h5a/b, bound_h6a/b
  class-table/character checks use propext only. The four small class tables
  are reconstructed from the actual permutation subsets in Lean.
  complete_pair_closures, equal_budgets, actual_small_intersections use
  compiled native_decide (generated native axiom plus propext), not
  kernel-only reduction. rational_separation uses propext, Classical.choice,
  Quot.sound (ordinary Lean logical dependencies).
- SeparationOrbit.lean exit 0, graph_exact uses propext, Quot.sound.
  SeparationOrbitData.lean exit 0; valid_edges5/6 and closed_graph5/6 use
  compiled native_decide; all_indices5/6 have the corresponding closure
  axiom plus propext, Quot.sound. Witness normalization checks use propext.
  Completeness of the ordered carrier itself uses the independent exact
  Python enumeration.
- SeparationCharacterData.lean exit 0; all 31 deduplicated class-table
  arithmetic records passed; 15 use kernel decide (propext), 16 use compiled
  native_decide (printed generated native decision axiom plus propext).
  exactly_one_budget_collision5 and exactly_one_budget_collision6 use
  kernel reduction and report **no axioms**. That finite statement is over
  the committed, verified data, not all Nielsen classes.

The ordinary central-idempotent reduction argument remains an explicitly
imported classical proof boundary. No claim of a Lean theorem establishing
omega>2, universal separation, or an unspecified beta objective.

## Full anchored long-cycle pattern census and general tail comparison

Local Lean 4.34.0-rc2:
- TailDominance.lean passed. Finite Abel summation and strict equal-mass/
  zero-base comparisons report propext, Quot.sound; tail injectivity
  reports propext; strict Boolean checker soundness reports propext,
  Classical.choice, Quot.sound. The unique-min gap and the exact integer
  comparison 2^5 < (8-2)^2 report no axioms.
- AnchoredPatternCertificate.lean, AnchoredPatternData.lean passed:
  63 positive-pattern literal pure braid witness records (57 uniform,
  six secondary) and classification row counts checked by kernel decide.
  Representative witness and row count axioms: propext only.
- AnchoredCharacterData.lean passed 43 distinct arithmetic table records:
  15 kernel / 28 compiled native_decide. Separate class-table provenance
  and the ordinary reduction proof are maintained as above.
- AnchoredPairData.lean passed: all 12 S5 and 103 S6 distinct profile-vector
  pairs for each of pure and colored components pass arithmetic checks
  (propext only); all four pair-count theorems report no axioms.
  Every one of the 103 strict pairs passes the direct tail guard, and the
  other 12 satisfy the certified secondary minimum guards.

The finite census scope is 1,216 anchored ordered patterns, 84,618 ordered
inner classes, 253,854 balanced cuts; two independent fixed-anchor
enumerations and opposite multiplier subgroup closures. Compressed
canonical-content digests:
- S5 8ca4c2a174d33b6db585a6d654138458b7bd94b86663c424d57a3e4cd1a38ff0
- S6 df76e0e6ee8e848900fbe9732e6c18ed4b32a1e849409288a66282865a2848ce

Pattern classification and negative completeness of the typed carriers
are the exact Python census/replay; Lean checks the generated positive
witness arithmetic, literal paths, summary and pair records, not the
entire enumeration natively. The bound omega<5/2 (from the cited
published upper bound) and classical character reduction are imported.
No claim that omega>2.

Final anchored lane: all 20 Python tests passed; generated data binding
check passed. The full compressed census has an independently replayed
pair audit with 115 distinct conflicting profile-vector pairs per move
mode: 103 direct tail/unique-min guards and 12 secondary guards. All
four pair-count theorems report no axioms; all 230 mode-specific pair
arithmetic checks pass kernel reduction (propext).

Hosted PR #2 run 49256306465: finite job passed; Lean action failed before
build because lake-manifest.json was missing. We added the manifest using
the identical pinned Mathlib revision and its source manifest's transitive
pins. Local Lake 4.34.0-rc2 accepted the manifest against the source-pinned
package cache (lake env lean --version exit 0); PR #2 and #3 branches have
been reconciled. The full hosted Lean build still requires a successful
rerun. This does not promote the earlier Mathlib-dependent proofs.

# Research gate

| ID | Obligation | Acceptance boundary |
|---|---|---|
| FGT-01 | Finite moment composition | Core Lean theorem without placeholders and axiom report |
| FGT-02 | Multivariate prime-coordinate representation | Compile Profile.lean, prove product, at-one and all integer moments; connect with character multiset |
| FGT-03 | Arbitrary-group tensor support decomposition | Compile Intersection.lean, source-bound coset bijections, coefficientwise identity; bind to abstract tensor/isomorphism and field-generic matrix rank |
| FGT-04 | Degree certificate producer | Independently check an irreducible character table or split algebra decomposition; reject forged degrees even if sum squares matches |
| FGT-05 | Nielsen/Hurwitz orbit profiles | Explicit tuple input with ambient group, conjugacy classes, product and generation checks. A move can change the profile: use orbit-level invariant only with closure certificate |
| FGT-06 | Spectral boundary | Bind to source-pinned Strassen and Wedderburn statements; geometric normalization and modular distinction; no imported proof silently relabeled native |
| FGT-07 | Shared native machinery | Build and replay pinned finite-math-kernels certified_records adapter, extend into arbitrary precision for profiles; retain independent Python and Lean controls |

Reference scope: synthetic S3/S4, plus the independently recomputed N5 ordered S5/S6 testbeds and their enlarged type spaces. See docs/nielsen-s5-s6.md.

## FMK boundary

Pinned https://github.com/larsbx/finite-math-kernels/tree/1848ecc80c7095451b8e7d2a789818df3807be3a .
The optional fgt/fmk.py adapter uses kernel/certified_records/codec.py at
blob 924c76e2e17cd7b671ab43190d4200d6f024f94a. Follow that repository's
build-certified-records-py command; place its kernel directory on PYTHONPATH
and point CERTIFIED_RECORDS_EXT to the built extension. Validate the 64-bit
record on both producer and replay. The adapter is not exercised without
the actual Mojo codec, because a fallback parser would confuse authorities.
Unbounded profile arithmetic uses Python integers and Lean naturals;
the transport schema's range is not a bound on the mathematics.

FGT-05 has an initial exact certificate and adversarial controls for one S3
orbit; next connect the group/tuple provenance to actual S5/S6 data and
accept independently certified character degrees per cut. The general
finite path/closure theorem is not a bound on the size of those orbits.

FGT-04/05: independently replayed degree and orbit certificates for the actual N5 testbed scope and analogous S5 scope. Native group-algebra proof and formal binding of class-table data to Lean remain open; no minimizer or witness-label gate from novelty-lab is closed by these results. Next investigate other conjugacy patterns for order-colliding but degree-distinct cuts.

The scoped strict-separation gate now has two explicit equal-budget
minimum-cut witnesses, independently enumerated complete ordered carriers,
and source-bound Lean small intersection certificates. See
docs/equal-budget-separation.md. Next obligations: formalize the
ordinary-character/cyclotomic reduction argument natively, derive a
classification or lower-bound criterion for when balanced split budgets
force profile collision/separation, and test profile-aware selection
against the original N5 objective rather than silently changing it.

The general finite tail-dominance criterion and complete S5/S6
long-cycle-anchored classification are now in the corresponding census
lane. Next: handle ordered Nielsen types without long cycles via a
centralizer-based normalization for arbitrary cycle shapes; formalize the
ordinary-character/cyclotomic reduction, and extend to larger degrees with
resource-bounded exact certificates. The present count is not an
unrestricted Nielsen-class result.

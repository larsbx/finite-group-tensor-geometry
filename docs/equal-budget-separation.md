# Equal-budget separating Nielsen witnesses (2026-12-14)

## Result

Two exact examples show that the character-degree refinement can improve
even the **minimum** balanced-cut coupling, rather than only the profile at
a non-minimizing cut.

Use the Hurwitz convention `(a,b) -> (b,b^-1 a b)` and apply the first
adjacent generator twice (literal move codes [0,0]). The move is pure:
the ordered conjugacy types are unchanged. Both endpoints generate their
entire ambient symmetric group and have product one. All three literal
balanced-cut budgets (A-order, B-order, intersection-order, product-order)
are identical before and after, including prime factors and relative
indices, using cut positions 0-based.

| Ambient | Ordered conjugacy cycle types | Cut | Unique minimum order | Before | After |
|---|---|---|---:|---|---|
| S5 | (3,1,1); (5); (2,1,1,1); (3,2) | {0,2} | 6 | S3 | C6 |
| S6 | (4,1,1); (6); (3,2,1); (2,2,2) | {0,3} | 8 | D8 (order 8) | C4 × C2 |

Here D8 means the dihedral group of eight elements.
The small groups are certified by literal normal forms r^i s^j:
orders of r are 3 and 4 respectively, s has order two, and conjugation by s
inverts r before the move and commutes with r after it. These normal form
sets are exactly the actual cut intersection. No isomorphism conclusion is
drawn solely from an order or number of conjugacy classes.

### Full budget equality

| Ambient | Cut | Before and after (A,B,H,AB) |
|---|---|---|
| S5 | {0,1} | (60,120,60,120) |
| S5 | {0,2} | (6,120,6,120) |
| S5 | {0,3} | (120,120,120,120) |
| S6 | {0,1} | (720,72,72,720) |
| S6 | {0,2} | (720,120,120,720) |
| S6 | {0,3} | (8,720,8,720) |

The four small multiplication algebras have certified degree multisets
[1,1,2], [1,1,1,1,1,1], [1,1,1,1,2], and eight ones.

Thus the unique minimizing cut carries the exact polynomial

- S5: 2 + 4 X_2 before; 6 after.
- S6: 4 + 4 X_2 before; 8 after.

For the normalized unweighted spectral minimum of log_2(sum d^sigma)
across the three cuts, put z=2^(sigma-2). For 2≤sigma≤3 we have
1≤z≤2: the before moments are ≤10 and ≤12 respectively, while other
cut moments are ≥60 and ≥72. Therefore the same cut minimizes for the
whole interval. At sigma=2 the minima agree; for every 2<sigma≤3 their
difference (before minus after) is log_2((2+2^sigma)/6) and
log_2((4+2^sigma)/8), respectively, and is positive.

This separates the formal profile and the unweighted minimum as an algebraic
one-parameter family. It does not prove omega>2. Actual complex spectral
realization of a perimeter >2 remains conditional on omega>2 (and Euclidean
normalization remains sigma=2). For any selection rule based solely on the
recorded cardinality budgets, the same budget input is supplied at both
endpoints. No unspecified beta-dependent objective is redefined or claimed
to have been verified.

## Complete ordered inner Nielsen carriers

The N5 earlier (T,T,C,C) negative result is preserved, not overwritten.
Here a different ordered pattern with four distinct types is explicitly
declared in each ambient group. A unique long cycle is normalized to the
standard cycle, leaving its rotations as the entire residual centralizer.
Producer enumerates two other entries and solves for the third; an
independent replay chooses a different solved entry, uses prefix/suffix
rather than cyclic product, left multiplication for subgroup closure and
rotation minimization. Every candidate is checked for product one and
generation of S_n. We compute the 6 pure Artin generators and inverses
on the ordered carrier, not full B4 on the fixed ordered pattern.

| Ambient | Ordered classes | Pure-braid components | Cuts | Literal intersections incl. literal witnesses |
|---|---:|---|---:|---:|
| S5 | 15 | [15] | 45 | 13 |
| S6 | 75 | [75] | 225 | 52 |

S5 has six distinct full ordered cardinality-budget patterns, exactly one
of which contains multiple degree-profile records. S6 has 51 patterns,
also exactly one such conflict. These are bounded census results.
The S6 order 24 intersections also have two degree multisets
(1,1,1,1,1,1,3,3) and (1,1,2,3,3); no isomorphism identification is
asserted from those degrees.

## Proof and trust boundary

- The ordinary character-idempotent reduction and finite-field guard are
  as in [the prior N5 certificate](nielsen-s5-s6.md). All literal groups
  and class algebra arithmetic replay independently in Python. The
  finite search used deterministic pseudorandom seed 20261214+n to find
  candidate witnesses; the certified endpoints, not the search, carry
  authority. No optimality claim about witness size is made.
- Lean `SeparationWitness` proves reachability soundness/completeness for
  a closed finite word carrier; generators and inverse generators are
  explicit. The four chosen small groups' normal form checks and
  class-sum multiplication arithmetic are kernel-reduced. The class
  partition and table are checked against the actual small permutation
  groups inside Lean; the ordinary central-idempotent reduction theorem
  remains classical imported mathematics. Larger pair closures, budget
  equality, and equality of actual intersections with the small groups use
  compiled `native_decide` and print the generated native decision axiom.
- `SeparationOrbitData` checks all actual ordered graph edges (move word
  and conjugating permutation), closure and reachability of the full
  supplied finite carrier. These checks use compiled decisions, with
  the generic reachability theorem checked in the kernel. The separate
  assertion that there are no omitted ordered inner classes is supported
  by the independent enumeration, not a universal Lean census theorem.
- `SeparationCharacterData` checks all deduplicated class algebra records
  and the exact collision counts of full budget patterns in these scoped
  carriers, with separate arithmetic and data provenance.
- These examples establish strict finite discrimination, not a new lower
  bound on matrix multiplication, an invariant of individual Hurwitz
  states, or a theorem about all Nielsen classes.

## Replay

```sh
python -m fgt.separation --produce
python -m fgt.separation
python -m fgt.lean_separation_data --check
python -m unittest discover -s tests -v
lake build
```

JSON canonical-content SHA-256:
- S5: 7d3b64d9f61bf374c0b05042dc3843ba745bcc9e72f1707512cf6e4053f61220
- S6: 9d5a75b04fed04ab0809ebd1e50914075f7468523cb93dfd1e061944f2e0665a

## General sufficient separation criterion

Suppose two tuples have the same full cut budgets; both have the same
unique minimizing cut by order m; one cut intersection is abelian and the
other nonabelian. Their profiles differ because a nonabelian finite group
has an irreducible degree >1 while an abelian group has only degree one.
For every sigma>2 the nonabelian moment exceeds m. If the cubic moment of
the nonabelian intersection is less than the order of *each* other cut
intersection at both endpoints, the unique minimizing cut remains the
same for every sigma in [2,3]. This is the elementary domination argument
instantiated by the two certificates above; it is not a necessary
criterion for strict separation.

The 31 distinct class-table records pass the local Lean replay, 15
kernel-reduced and 16 compiler-checked. The two exact statements counting
full-budget collision patterns have no axioms. See verification.md for
the separate native and imported boundaries.

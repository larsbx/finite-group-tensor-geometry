# Exact S5/S6 Nielsen-cut character profiles (2026-12-14)

## Scope and source

This follows the public N5 research object's ordered inner-class testbed
[novelty-lab/docs/candidates/N5.md at f4e1fd8](https://github.com/larsbx/novelty-lab/blob/f4e1fd884ec8541bf6a622a07e2a51dcbaacbea4/docs/candidates/N5.md).
The artifact is a new independent recomputation, not the old exploratory
logarithmic census. It does not choose or redefine the N5 budget minimizer.

For n=5,6 let T be the class of transpositions and C the class of n-cycles
in S_n. We compute product-one generating 4-tuples of type (T,T,C,C)
modulo simultaneous conjugation, and separately of all six arrangements
of the multiset {T,T,C,C}. The full Hurwitz action is only on the enlarged
carrier. For the ordered carrier we use six Artin pure-braid words and
their inverses, then separately include the two same-class neighbor
exchanges and their inverses. Words are listed literally in the certificates.
All three balanced complementary cuts are recorded; all subgroup orders,
product orders, indices and prime-factor budgets are included, without
selecting a minimizer.

## Enumeration and orbit certificates

Fix the first C entry to the standard cycle. Its centralizer consists of
its n rotations: a commuting permutation is determined by the image of
one point, and that image determines it as a power of the cycle. Enumerate
the two transpositions, then solve for the remaining C by the product-one
equation. Check it has the prescribed cycle type and the generated subgroup
has order n!. Canonicalize by the n rotations. This enumerates exactly the
inner classes, not all labeled elements of S_n^4.

The independent replay instead cyclically rotates the product equation to
solve the missing entry, uses left multiplication for subgroup closure,
and compares canonical states by the rotations. The certificate lists all
edges with actual conjugating permutations, all component roots, and paths
to every state. It rejects omitted or forged edges/paths, extra classes,
and a move-set or scope mismatch. Because each Hurwitz move is equivariant
under simultaneous conjugation, these lifted edges determine the quotient
action. We make no claim about Nielsen classes with other conjugacy data.

| Ambient | Ordered classes | Ordered pure component | Enlarged classes | Full component | Ordered cuts | Enlarged cuts |
|---|---:|---:|---:|---:|---:|---:|
| S5 | 10 | 10 | 60 | 60 | 30 | 180 |
| S6 | 12 | 12 | 72 | 72 | 36 | 216 |

Both also have a single component for the declared ordered colored move set.

## Degree certificate theorem (classical input isolated)

Let H be any of these literal intersections, m=|H|≤720. Its exponent
divides 60, verified on every element. Work modulo p=1021>720; p is
prime and r=110 has order 60 modulo p. These finite guards are checked by
integer arithmetic.

For the classical central primitive idempotent of a complex irreducible
character chi with degree d, use

    e_chi = (d/m) sum_{g in H} chi(g^-1) g.

Source: [Representation theory of finite groups I, Section 3.2](https://mathvideos.org/representation-theory-of-finite-groups-i/rtfg-i-notes-3-2/);
see also [Van Gelder and Olteanu, Primitive central idempotents](https://arxiv.org/pdf/1302.3882).
The character values are sums of 60th roots of unity, so all coefficients
belong to Z[zeta_60,1/m]. Reduce by zeta_60 -> r. The reduction is a ring
homomorphism because r has exact order 60 in characteristic coprime to 60
and m is invertible modulo p. Every reduced idempotent is nonzero:
its identity coefficient times m is d², nonzero modulo p since
0<d²≤m<p. Orthogonality and sum-to-one survive reduction.

The center of the group algebra has dimension k=# conjugacy classes
(the class sums are a basis), and there are k ordinary irreducible
characters. Thus the reduced idempotents form an orthogonal basis.
Any other complete family of k nonzero orthogonal central idempotents
must be the same up to permutation: in the reduced idempotent basis
each coordinate of an idempotent is 0 or 1; the k disjoint nonempty
supports partition k coordinates, so each is a singleton.

Consequently, if the certificate supplies k orthogonal nonzero idempotents
summing to one, then the least residue of m times the identity coefficient
of each one is exactly the ordinary degree squared, not merely a
congruence. Check d*d=that residue and 0<d*d≤m. This argument needs no
floating-point arithmetic, roots over R, Brauer-character tables or guess
from a sum-of-squares identity.

The producer computes the class multiplication algebra by literal product
counts, finds a separating central element by a Krylov linear relation over
F_p, and builds idempotents by Lagrange polynomial projectors. The verifier
does not trust that separator search: it reconstructs the multiplication
table independently by inverse-product counts at class representatives,
validates the entire class partition and every orthogonality, idempotence,
coverage and trace identity. It binds the artifact to the actual cut
intersection computed from the source tuple via a digest of its elements.

## Results

The independent replay accepts 12 distinct literal groups in the S5 enlarged
census and 45 in S6. Tables below give ordered cut incidence counts, not
counts of distinct groups.

| order | S5 ordered cuts | degrees (S5) |
|---:|---:|---|
| 1 | 2 | 1 |
| 2 | 2 | 1,1 |
| 3 | 6 | 1,1,1 |
| 120 | 20 | 1,1,4,4,5,5,6 |

| order | S6 ordered cuts | degrees (S6) |
|---:|---:|---|
| 1 | 1 | 1 |
| 2 | 2 | 1,1 |
| 3 | 4 | 1,1,1 |
| 4 | 2 | 1,1,1,1 |
| 6 | 9 | 1,1,2 |
| 8 | 5 | 1,1,1,1,2 |
| 24 | 2 | 1,1,1,1,1,1,3,3 |
| 72 | 4 | 1,1,1,1,2,4,4,4,4 |
| 720 | 7 | 1,1,5,5,5,5,9,9,10,10,16 |

**Negative result:** in both enlarged testbeds every occurring order has
exactly one degree multiset. The polynomial profile does not improve
separation by intersection order on these specific testbeds. This is not a
general theorem about all Nielsen orbits or all subgroups of S5/S6.

## Reproduction and trust boundaries

- `python -m fgt.census` checks committed artifacts; `--produce` deterministically generates them.
- `python -m fgt.lean_character_data --check` checks generated Lean class-table inputs against the literal data.
- `python -m unittest discover -s tests -v` tests census and degree-cert failures.
- `CharacterCertificate.lean` contains the finite-field guard and modular
  residue lifting lemma. `CharacterData.lean` targets complete arithmetic
  replay on deduplicated class tables; the literal class-algebra provenance is
  checked by Python, not assumed a native Lean group theorem.
- Classical central idempotent construction, cyclotomic reduction, and the
  irreducible-character count are separately imported mathematical facts;
  the proof argument here is not a Lean formalization of ordinary character
  theory.
- Direct tensor isomorphism and abstract field-generic rank remain separate.
- FMK native codec acceptance remains pending; no native Mojo execution is
  fabricated.

Local arithmetic replay accepted all 14 deduplicated class-table records.
Seven use kernel reduction and seven use compiled Lean decisions (their
generated native decision axiom is printed); the finite
`no_same_order_separation` theorem uses kernel reduction and has no axioms.
Pure kernel checking of every large class table exceeded the local budget.
See [verification evidence](verification.md).

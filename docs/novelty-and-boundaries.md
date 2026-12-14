# Novelty and dependency audit (2026-12-14)

## Prior art and precise scope

1. Liebeck and Shalev, *Character Degrees and Random Walks in Finite Groups of Lie Type*, Proc. LMS 90 (2005), [DOI 10.1112/S0024611504014935](https://doi.org/10.1112/S0024611504014935): finite-group zeta function `zeta_H(t)=sum_{rho} d_rho^{-t}`. Thus the weighted degree profile is not a new abstract invariant: it is a finite Dirichlet polynomial at a shifted argument.
2. Bohr's prime-variable lift of Dirichlet polynomials is standard; see [The Local Embedding Problem for Hardy Spaces of Dirichlet Series, §2](https://arxiv.org/abs/2609.11560). Our prime-variable polynomial is the Bohr encoding of `zeta_H(-2-t)`, not a claim to a new transform.
3. Cohn, Kleinberg, Szegedy, Umans, [Group-theoretic Algorithms for Matrix Multiplication](https://people.csail.mit.edu/virgi/6.890/papers/groupmatrix.pdf): splitting-field group-algebra decomposition and the omega moment of character degrees are established. A complexity bound requires a separate triple-product-property restriction; the intersection factorization is not such a bound.
4. Wigderson and Zuiddam, [Asymptotic Spectra: Theory, Applications and Extensions](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf), Section 12.4, Corollary 12.24: the complex matrix-multiplication spectral interval is connected; its endpoints are 4 and 2^omega for size two.
5. OpenAI, [Euclidean geometry in the asymptotic spectrum of tensors (2026-11-24)](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026), Theorem 1.1: physical price is W(S) times the logarithm of a normalized spectral point. With three sites W(S) is half the perimeter, so the normalized Euclidean spectral perimeter is exactly 2. The split semisimple coupling price therefore only retains order in a Euclidean realization.
6. Zhou, [Asymptotic Spectral Geometry and the Complexity of Tensors](https://arxiv.org/abs/2611.38525): third-order spectral geometry over arbitrary fields. OpenAI, [Arithmetic tensor geometry (2026-12-11)](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026): related but not a dependency of the finite claims.

Search terms included finite group representation zeta/character degrees, Bohr transforms of Dirichlet polynomials, group algebra multiplication tensor spectral points, Nielsen tuple subgroup intersections balanced cut, and Hurwitz action character degrees. No direct precedent for the **Nielsen-cut application** was identified by this focused search. Neither the factorization nor the application is asserted to be historically novel. No proof of absence of prior art is possible from these results.

## Native vs imported

- For finite subgroups A,B of any group G, their intersection H admits a multiplication-fiber torsor equivalence (no normality needed). For transversals a_i H and H b_j, the maps (i,h) -> a_i h, (h,j) -> h b_j and (i,h,j) -> a_i h b_j are bijective onto A, B, AB respectively.
- The literal multiplication relation becomes i=i', j=j', h*k=m; the coefficient indicator of that relation gives the tensor product of the two wires and the intersection tensor over any field. The Lean intersection module targets basis indexing and support, not a library-specific abstract tensor object or rank API.
- Over a splitting field in nonmodular characteristic, Wedderburn decomposition gives a direct sum of square matrix multiplication tensors; it is an imported representation-theoretic theorem. For complex spectral points, the resulting profile evaluated at an attainable sigma is sum d^sigma. Do not characterize the whole asymptotic spectrum in this repository.
- The character-degree data in test fixtures is supplied data. Sum of squares alone does not establish the data is the complete irreducible character list. No GAP character producer or independently verified character table is yet accepted.
- The integer moments at offsets k≥0 are exact algebraic quantities, not claims that 2+k is an attainable spectral perimeter. If omega=2, all semisimple spectral evaluations collapse to order, while the formal polynomial still distinguishes distinct degree histograms.
- Modular characteristic is separate: rank of a multiplication tensor in characteristic dividing group order does not establish an asymptotic spectral separation.

## A concrete negative result

Balanced intersection profiles are **not Hurwitz invariants**. Take a=(23), b=(12) in S3. The tuple (a,b,b,a) generates S3, has product 1 and every entry is a transposition. Its balanced cut intersection orders, counted once per complementary pair, are 1,6,6. Under the elementary Hurwitz move on the first two entries (a,b)->(b,b^-1 a b), the new tuple has orders 2,6,6. Indeed b^-1 a b=(13); the two pairs in the exceptional cut now both generate a subgroup containing (12). The minimum coupling changes from 1 to 2. The move preserves total group, product and multiset of conjugacy classes.

A profile on a tuple is consequently a state-dependent observable. A candidate braid-orbit invariant is the set or multiset of profiles over the *entire* orbit with certified orbit closure; a partial traversal must be explicitly inconclusive.

### Orbit-level refinement

The complete orbit of this seed under the three Hurwitz generators and their
inverses has 24 distinct tuples. The finite path-and-closure certificate
shows exactly 12 tuples of each balanced intersection-order multiset:
(1,6,6) and (2,6,6). A generic Lean theorem proves the certificate's
reachability/closure boundary. This is a concrete finite orbit result, not
a classification of all Nielsen classes.

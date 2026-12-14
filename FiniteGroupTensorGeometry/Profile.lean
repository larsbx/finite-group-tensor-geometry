import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Factorization.Basic

/-! Exact finite character-degree profiles. Input degrees are explicit positive
integers; their identification with irreducible representations is separate. -/

namespace FiniteGroupTensorGeometry
open scoped BigOperators
open MvPolynomial

noncomputable def degreeTerm (d : ℕ) : MvPolynomial ℕ ℕ :=
  monomial d.factorization (d ^ 2)

noncomputable def profile {ι : Type*} [Fintype ι] (degrees : ι → ℕ) :
    MvPolynomial ℕ ℕ :=
  ∑ i, degreeTerm (degrees i)

theorem degreeTerm_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    degreeTerm (a * b) = degreeTerm a * degreeTerm b := by
  simp [degreeTerm, Nat.factorization_mul ha hb, mul_pow, monomial_mul_monomial]

theorem profile_prod {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (b : κ → ℕ) (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) :
    profile (fun ij : ι × κ => a ij.1 * b ij.2) = profile a * profile b := by
  unfold profile
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    degreeTerm_mul (ha i) (hb j)

theorem profile_at_one {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    eval (fun _ => (1 : ℕ)) (profile a) = ∑ i, (a i)^2 := by
  simp [profile, degreeTerm, eval_monomial, Finsupp.prod]

theorem profile_at_prime_powers {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (ha : ∀ i, a i ≠ 0) (k : ℕ) :
    eval (fun p : ℕ => p ^ k) (profile a) = ∑ i, a i ^ (2 + k) := by
  unfold profile
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [degreeTerm, eval_monomial, pow_add]
  congr 1
  change (∏ p ∈ (a i).factorization.support, (p ^ k) ^ (a i).factorization p) = _
  calc
    _ = ∏ p ∈ (a i).factorization.support, (p ^ (a i).factorization p) ^ k := by
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_mul, Nat.mul_comm k]
    _ = ((a i).factorization.prod (· ^ ·)) ^ k := by
      rw [Finset.prod_pow]
      rfl
    _ = _ := by rw [Nat.prod_factorization_pow_eq_self (ha i)]

end FiniteGroupTensorGeometry

#print axioms FiniteGroupTensorGeometry.degreeTerm_mul
#print axioms FiniteGroupTensorGeometry.profile_prod
#print axioms FiniteGroupTensorGeometry.profile_at_one
#print axioms FiniteGroupTensorGeometry.profile_at_prime_powers

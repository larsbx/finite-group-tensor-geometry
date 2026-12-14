import Init

/-! A dependency-light finite core: moments of a list of character degrees.
This is a statement about supplied degree data, not a proof of its representation-theoretic provenance. -/
namespace FiniteGroupTensorGeometry

def mulDegrees (a b : List Nat) : List Nat :=
  a.flatMap fun x => b.map fun y => x*y

def moment (k : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x^(2+k) + moment k xs

theorem moment_append (k : Nat) (a b : List Nat) :
    moment k (a ++ b) = moment k a + moment k b := by
  induction a with
  | nil => simp [moment]
  | cons x xs ih => simp [moment, ih, Nat.add_assoc]

theorem moment_scale (k x : Nat) (b : List Nat) :
    moment k (b.map fun y => x*y) = x^(2+k) * moment k b := by
  induction b with
  | nil => simp [moment]
  | cons y ys ih =>
    simp [moment, ih, Nat.mul_pow, Nat.mul_add]

theorem moment_product (k : Nat) (a b : List Nat) :
    moment k (mulDegrees a b) = moment k a * moment k b := by
  induction a with
  | nil => simp [mulDegrees, moment]
  | cons x xs ih =>
    change moment k ((b.map fun y => x*y) ++ mulDegrees xs b) = (x^(2+k) + moment k xs) * moment k b
    rw [moment_append, moment_scale, ih, Nat.add_mul]

example : moment 0 [1,1,1,1,1,1] = moment 0 [1,1,2] := by decide
example : moment 1 [1,1,1,1,1,1] ≠ moment 1 [1,1,2] := by decide

end FiniteGroupTensorGeometry

#print axioms FiniteGroupTensorGeometry.moment_append
#print axioms FiniteGroupTensorGeometry.moment_scale
#print axioms FiniteGroupTensorGeometry.moment_product

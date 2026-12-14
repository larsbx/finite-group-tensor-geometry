import Init

/-! An exact finite comparison kernel. The entries of a mass list are the
integer weights d² times the multiplicity of degree d, at indices d-1.
No real powers or logarithms are needed. The same formal identity applies
to rational tests after multiplication by a common positive denominator. -/
namespace FiniteGroupTensorGeometry.TailDominance

def mass : List Nat → Nat
  | [] => 0
  | a::as => a + mass as

def tails : List Nat → List Nat
  | [] => []
  | a::as => (a + mass as) :: tails as

/-- The increment list represents the successive differences of an increasing
test function. Missing increments are zero. -/
def dot : List Nat → List Nat → Nat
  | [], _ => 0
  | a::as, ds => a * ds.headD 0 + dot as ds.tail

def evalFrom : List Nat → List Nat → Nat → Nat
  | [], _, _ => 0
  | a::as, ds, base =>
    a*(base + ds.headD 0) + evalFrom as ds.tail (base + ds.headD 0)

/-- Finite Abel summation: evaluating an increasing test is exactly
evaluating its nonnegative increments on the upper-tail masses. -/
theorem summation_by_parts (xs ds : List Nat) (base : Nat) :
    evalFrom xs ds base = mass xs * base + dot (tails xs) ds := by
  induction xs generalizing ds base with
  | nil => simp [evalFrom,mass,tails,dot]
  | cons a as ih =>
    simp only [evalFrom,mass,tails,dot,ih,Nat.add_mul,Nat.mul_add]
    ac_rfl

theorem tails_injective {xs ys : List Nat} (h : tails xs = tails ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [tails] at h ⊢
  | cons a as ih =>
    cases ys with
    | nil => simp [tails] at h
    | cons b bs =>
      have h' : (a + mass as)::tails as = (b + mass bs)::tails bs := h
      have ht := (List.cons.inj h').2
      have he := ih ht
      subst bs
      have ha : a = b := Nat.add_right_cancel (List.cons.inj h').1
      subst b
      rfl

inductive PointLE : List Nat → List Nat → Prop where
  | nil : PointLE [] []
  | cons {a b : Nat} {as bs : List Nat} :
      a ≤ b → PointLE as bs → PointLE (a::as) (b::bs)

/-- At least one strictly larger tail at a strictly positive increment,
with all the remaining tails weakly larger. -/
inductive StrictAt : List Nat → List Nat → List Nat → Prop where
  | here {a b d : Nat} {as bs ds : List Nat} :
      a < b → 0 < d → PointLE as bs → StrictAt (a::as) (b::bs) (d::ds)
  | later {a b d : Nat} {as bs ds : List Nat} :
      a ≤ b → StrictAt as bs ds → StrictAt (a::as) (b::bs) (d::ds)

theorem dot_mono {xs ys : List Nat} (h : PointLE xs ys) (ds : List Nat) :
    dot xs ds ≤ dot ys ds := by
  induction h generalizing ds with
  | nil => exact Nat.le_refl 0
  | @cons a b as bs hab hrest ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) (ih ds.tail)

theorem dot_strict {xs ys ds : List Nat} (h : StrictAt xs ys ds) :
    dot xs ds < dot ys ds := by
  induction h with
  | @here a b d as bs ds hab hd rest =>
    exact Nat.add_lt_add_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hab hd) (dot_mono rest ds)
  | @later a b d as bs ds hab rest ih =>
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right d hab) ih

def pointLE : List Nat → List Nat → Bool
  | [], [] => true
  | a::as, b::bs => (a ≤ b) && pointLE as bs
  | _, _ => false

def strictLE : List Nat → List Nat → Bool
  | a::as, b::bs => ((a < b) && pointLE as bs) || ((a ≤ b) && strictLE as bs)
  | _, _ => false

theorem pointLE_sound {xs ys : List Nat} (h : pointLE xs ys = true) :
    PointLE xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact PointLE.nil
    | cons b bs => simp [pointLE] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [pointLE] at h
    | cons b bs =>
      simp only [pointLE, Bool.and_eq_true_iff, decide_eq_true_eq] at h
      exact PointLE.cons h.1 (ih h.2)

theorem strictLE_sound {xs ys ds : List Nat} (h : strictLE xs ys = true)
    (hlen : ds.length = xs.length) (hpos : ∀ d ∈ ds, 0 < d) :
    StrictAt xs ys ds := by
  induction xs generalizing ys ds with
  | nil => cases ys <;> simp [strictLE] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [strictLE] at h
    | cons b bs =>
      cases ds with
      | nil => simp at hlen
      | cons d ds =>
        have hd := hpos d (by simp)
        have htail : ds.length = as.length := by simpa using hlen
        have hp : ∀ e ∈ ds, 0 < e := by intro e he; exact hpos e (by simp [he])
        simp only [strictLE, Bool.or_eq_true, Bool.and_eq_true_iff, decide_eq_true_eq] at h
        rcases h with h | h
        · exact StrictAt.here h.1 hd (pointLE_sound h.2)
        · exact StrictAt.later h.1 (ih h.2 htail hp)

/-- With zero initial base, strict tail dominance also compares measures
of unequal total mass. For a positive increasing test the first increment
is positive as well as subsequent ones. -/
theorem tail_strict_eval_zero {xs ys ds : List Nat}
    (h : StrictAt (tails xs) (tails ys) ds) :
    evalFrom xs ds 0 < evalFrom ys ds 0 := by
  rw [summation_by_parts,summation_by_parts]
  simpa using dot_strict h

/-- With equal total mass, a strict tail comparison separates every test
whose increment is positive at the distinguished tail. -/
theorem equal_mass_strict_eval {xs ys ds : List Nat} (base : Nat)
    (hm : mass xs = mass ys) (h : StrictAt (tails xs) (tails ys) ds) :
    evalFrom xs ds base < evalFrom ys ds base := by
  rw [summation_by_parts,summation_by_parts,hm]
  exact Nat.add_lt_add_left (dot_strict h) _

/-- A domination guard for a unique minimizing cut. All integer quantities
may be cross-multiplied values with the same positive denominator. -/
theorem unique_min_from_gap (v cap gap : Nat) (others : List Nat)
    (hv : v ≤ cap) (hg : cap < gap) (ho : ∀ x ∈ others, gap ≤ x) :
    ∀ x ∈ others, v < x := by
  intro x hx
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hv hg) (ho x hx)

def masses (degrees : List Nat) (D : Nat) : List Nat :=
  (List.range D).map fun i => (degrees.filter (· == i+1)).length * (i+1)^2

theorem example_s5_tails :
    tails (masses [1,1,1,1,1,1] 2) = [6,0] ∧
    tails (masses [1,1,2] 2) = [6,4] := by decide

theorem example_s6_tails :
    tails (masses [1,1,1,1,1,1,1,1] 2) = [8,0] ∧
    tails (masses [1,1,1,1,2] 2) = [8,4] := by decide

/-- The two witness comparisons, for every positive second increment and
arbitrary nonnegative first increment and base. -/
theorem s5_strict (base d0 d1 : Nat) (hd : 0 < d1) :
    evalFrom (masses [1,1,1,1,1,1] 2) [d0,d1] base <
    evalFrom (masses [1,1,2] 2) [d0,d1] base := by
  apply equal_mass_strict_eval base (by decide)
  exact StrictAt.later (by decide) (StrictAt.here (by decide) hd PointLE.nil)

theorem s6_strict (base d0 d1 : Nat) (hd : 0 < d1) :
    evalFrom (masses [1,1,1,1,1,1,1,1] 2) [d0,d1] base <
    evalFrom (masses [1,1,1,1,2] 2) [d0,d1] base := by
  apply equal_mass_strict_eval base (by decide)
  exact StrictAt.later (by decide) (StrictAt.here (by decide) hd PointLE.nil)

def sumPower (ds : List Nat) (k : Nat) : Nat := ds.foldl (fun s d => s+d^k) 0

def tailDominates (small large : List Nat) : Bool :=
  let D := max (small.foldl max 0) (large.foldl max 0)
  strictLE (tails (masses small D)) (tails (masses large D))

structure Criterion where
  orders : List Nat
  before : List (List Nat)
  after : List (List Nat)
  selected : Nat

/-- Purely finite certificate gate for the uniform sufficient criterion. -/
def criterionCheck (c : Criterion) : Bool :=
  let k := c.selected
  let a := c.before[k]?.getD []
  let b := c.after[k]?.getD []
  let m := c.orders[k]?.getD 0
  (c.orders.length == 3) && (c.before.length == 3) && (c.after.length == 3) &&
  (k < 3) && (m > 0) &&
  ((c.before.map (fun ds => sumPower ds 2)) == c.orders) &&
  ((c.after.map (fun ds => sumPower ds 2)) == c.orders) &&
  (c.before++c.after).all (fun ds => ds.all (fun d => d>0)) &&
  (tailDominates a b || tailDominates b a) &&
  ((c.before.zipIdx).all (fun (ds,i) => (i==k) ||
      (sumPower a 3 < c.orders[i]?.getD 0) || tailDominates a ds) &&
     (c.after.zipIdx).all (fun (ds,i) => (i==k) ||
      (sumPower b 3 < c.orders[i]?.getD 0) || tailDominates b ds))

/-- Exact integer comparison underlying the secondary S3 minimum guard:
2^(5/2) < 6 follows by squaring positive quantities. The imported
matrix-multiplication upper bound omega < 5/2 is not a Lean claim here. -/
theorem s3_half_power_gap : 2^5 < (8-2)^2 := by decide

end FiniteGroupTensorGeometry.TailDominance
#print axioms FiniteGroupTensorGeometry.TailDominance.summation_by_parts
#print axioms FiniteGroupTensorGeometry.TailDominance.equal_mass_strict_eval
#print axioms FiniteGroupTensorGeometry.TailDominance.unique_min_from_gap
#print axioms FiniteGroupTensorGeometry.TailDominance.s5_strict
#print axioms FiniteGroupTensorGeometry.TailDominance.s6_strict

#print axioms FiniteGroupTensorGeometry.TailDominance.tails_injective
#print axioms FiniteGroupTensorGeometry.TailDominance.strictLE_sound

#print axioms FiniteGroupTensorGeometry.TailDominance.tail_strict_eval_zero

#print axioms FiniteGroupTensorGeometry.TailDominance.s3_half_power_gap

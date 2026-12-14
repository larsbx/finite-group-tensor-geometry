import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.Card

/-! The multiplication support and its exact coordinate factorization.
No commutativity, normality, or field hypotheses are used. -/

namespace FiniteGroupTensorGeometry

variable {G : Type*} [Group G]
variable (A B : Subgroup G)

def ProductSet : Set G :=
  {c | ∃ a : A, ∃ b : B, (a : G) * (b : G) = c}

def Fiber (c : G) := {ab : A × B // (ab.1 : G) * (ab.2 : G) = c}

/-- Every nonempty multiplication fiber is an intersection torsor. -/
def fiberEquiv (a : A) (b : B) : (A ⊓ B : Subgroup G) ≃ Fiber A B ((a : G) * (b : G)) where
  toFun h :=
    ⟨(⟨(a : G) * (h : G), A.mul_mem a.property h.property.1⟩,
      ⟨(h : G)⁻¹ * (b : G), B.mul_mem (B.inv_mem h.property.2) b.property⟩), by
        change (a : G) * (h : G) * ((h : G)⁻¹ * (b : G)) = _
        group⟩
  invFun x := ⟨(a : G)⁻¹ * (x.val.1 : G), by
    constructor
    · exact A.mul_mem (A.inv_mem a.property) x.val.1.property
    · have hx := x.property
      have he : (a : G)⁻¹ * (x.val.1 : G) = (b : G) * (x.val.2 : G)⁻¹ := by
        calc
          _ = (a : G)⁻¹ * ((x.val.1 : G) * (x.val.2 : G)) * (x.val.2 : G)⁻¹ := by group
          _ = _ := by rw [hx]; group
      rw [he]
      exact B.mul_mem b.property (B.inv_mem x.val.2.property)⟩
  left_inv h := by
    apply Subtype.ext
    change (a : G)⁻¹ * ((a : G) * (h : G)) = (h : G)
    group
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · change (a : G) * ((a : G)⁻¹ * (x.val.1 : G)) = _
      group
    · change ((a : G)⁻¹ * (x.val.1 : G))⁻¹ * (b : G) = _
      have hx := x.property
      calc
        _ = (x.val.1 : G)⁻¹ * ((a : G) * (b : G)) := by group
        _ = (x.val.2 : G) := by rw [← hx]; group

theorem fiber_card (a : A) (b : B) :
    Nat.card (Fiber A B ((a : G) * (b : G))) = Nat.card (A ⊓ B : Subgroup G) :=
  Nat.card_congr (fiberEquiv A B a b).symm

/-- Coordinates on A use left cosets; coordinates on B use right cosets.
The hypotheses are checked transversal properties, not a postulated output bijection. -/
structure Transversals (I J : Type*) where
  left : I → A
  right : J → B
  left_unique : ∀ i i', ((left i' : G)⁻¹ * (left i : G)) ∈ (A ⊓ B) → i = i'
  right_unique : ∀ j j', ((right j : G) * (right j' : G)⁻¹) ∈ (A ⊓ B) → j = j'
  left_cover : ∀ a : A, ∃ i, ∃ h : (A ⊓ B : Subgroup G), (a : G) = (left i : G) * (h : G)
  right_cover : ∀ b : B, ∃ j, ∃ h : (A ⊓ B : Subgroup G), (b : G) = (h : G) * (right j : G)

/-- Canonical quotient index types supply the required transversals using choice.
For B we invert left-coset representatives to obtain right cosets. -/
noncomputable def canonicalTransversals (A B : Subgroup G) :
    Transversals A B (A ⧸ (A ⊓ B).subgroupOf A) (B ⧸ (A ⊓ B).subgroupOf B) where
  left := Quotient.out
  right := fun j => (Quotient.out j)⁻¹
  left_unique i i' h := by
    have he : ((Quotient.out i' : A) : A ⧸ (A ⊓ B).subgroupOf A) = Quotient.out i :=
      QuotientGroup.eq.mpr (by exact h)
    change Quotient.mk'' (Quotient.out i') = Quotient.mk'' (Quotient.out i) at he
    simpa only [Quotient.out_eq'] using he.symm
  right_unique j j' h := by
    have he : ((Quotient.out j : B) : B ⧸ (A ⊓ B).subgroupOf B) = Quotient.out j' :=
      QuotientGroup.eq.mpr (by
        change ((Quotient.out j : B) : G)⁻¹ * ((Quotient.out j' : B) : G) ∈ (A ⊓ B)
        simpa using h)
    change Quotient.mk'' (Quotient.out j) = Quotient.mk'' (Quotient.out j') at he
    simpa only [Quotient.out_eq'] using he
  left_cover a := by
    let i : A ⧸ (A ⊓ B).subgroupOf A := a
    have he : ((Quotient.out i : A) : A ⧸ (A ⊓ B).subgroupOf A) = a := by
      change Quotient.mk'' (Quotient.out i) = i
      exact Quotient.out_eq' i
    let h : (A ⊓ B : Subgroup G) :=
      ⟨((Quotient.out i : A) : G)⁻¹ * (a : G), QuotientGroup.eq.mp he⟩
    refine ⟨i,h,?_⟩
    change (a : G) = ((Quotient.out i : A) : G) * (((Quotient.out i : A) : G)⁻¹ * (a : G))
    group
  right_cover b := by
    let j : B ⧸ (A ⊓ B).subgroupOf B := b⁻¹
    have he : ((Quotient.out j : B) : B ⧸ (A ⊓ B).subgroupOf B) = b⁻¹ := by
      change Quotient.mk'' (Quotient.out j) = j
      exact Quotient.out_eq' j
    have hm : ((Quotient.out j : B) : G)⁻¹ * (b : G)⁻¹ ∈ (A ⊓ B) := QuotientGroup.eq.mp he
    let h : (A ⊓ B : Subgroup G) := ⟨(b : G) * ((Quotient.out j : B) : G), by
      simpa [mul_inv_rev] using (A ⊓ B).inv_mem hm⟩
    refine ⟨j,h,?_⟩
    change (b : G) = ((b : G) * ((Quotient.out j : B) : G)) * ((Quotient.out j : B) : G)⁻¹
    group

variable {A B}
variable {I J : Type*} (t : Transversals A B I J)

def leftCoord (i : I) (h : (A ⊓ B : Subgroup G)) : A :=
  ⟨(t.left i : G) * (h : G), A.mul_mem (t.left i).property h.property.1⟩

def rightCoord (h : (A ⊓ B : Subgroup G)) (j : J) : B :=
  ⟨(h : G) * (t.right j : G), B.mul_mem h.property.2 (t.right j).property⟩

def outputCoord (i : I) (h : (A ⊓ B : Subgroup G)) (j : J) : ProductSet A B :=
  ⟨(t.left i : G) * (h : G) * (t.right j : G),
   ⟨leftCoord t i h, t.right j, rfl⟩⟩

theorem left_injective : Function.Injective (fun q : I × (A ⊓ B : Subgroup G) =>
    leftCoord t q.1 q.2) := by
  rintro ⟨i,h⟩ ⟨i',h'⟩ he
  have he' : (t.left i : G) * (h : G) = (t.left i' : G) * (h' : G) := congrArg Subtype.val he
  have hl : (t.left i' : G)⁻¹ * (t.left i : G) = (h' : G) * (h : G)⁻¹ := by
    calc
      _ = (t.left i' : G)⁻¹ * ((t.left i : G) * (h : G)) * (h : G)⁻¹ := by group
      _ = _ := by rw [he']; group
  have hi : i = i' := t.left_unique i i' (by rw [hl]; exact (A ⊓ B).mul_mem h'.property ((A ⊓ B).inv_mem h.property))
  subst i'
  have hh : h = h' := Subtype.ext (mul_left_cancel he')
  subst h'
  rfl

theorem right_injective : Function.Injective (fun q : (A ⊓ B : Subgroup G) × J =>
    rightCoord t q.1 q.2) := by
  rintro ⟨h,j⟩ ⟨h',j'⟩ he
  have he' : (h : G) * (t.right j : G) = (h' : G) * (t.right j' : G) := congrArg Subtype.val he
  have hr : (t.right j : G) * (t.right j' : G)⁻¹ = (h : G)⁻¹ * (h' : G) := by
    calc
      _ = (h : G)⁻¹ * ((h : G) * (t.right j : G)) * (t.right j' : G)⁻¹ := by group
      _ = _ := by rw [he']; group
  have hj : j = j' := t.right_unique j j' (by rw [hr]; exact (A ⊓ B).mul_mem ((A ⊓ B).inv_mem h.property) h'.property)
  subst j'
  have hh : h = h' := Subtype.ext (mul_right_cancel he')
  subst h'
  rfl

noncomputable def leftEquiv : (I × (A ⊓ B : Subgroup G)) ≃ A :=
  Equiv.ofBijective _ ⟨left_injective t, fun a => by
    obtain ⟨i,h,ha⟩ := t.left_cover a
    exact ⟨(i,h), Subtype.ext ha.symm⟩⟩

noncomputable def rightEquiv : ((A ⊓ B : Subgroup G) × J) ≃ B :=
  Equiv.ofBijective _ ⟨right_injective t, fun b => by
    obtain ⟨j,h,hb⟩ := t.right_cover b
    exact ⟨(h,j), Subtype.ext hb.symm⟩⟩

theorem output_injective : Function.Injective (fun q : I × (A ⊓ B : Subgroup G) × J =>
    outputCoord t q.1 q.2.1 q.2.2) := by
  rintro ⟨i,h,j⟩ ⟨i',h',j'⟩ he
  have he' : (t.left i : G) * (h : G) * (t.right j : G) =
      (t.left i' : G) * (h' : G) * (t.right j' : G) := congrArg Subtype.val he
  have hl : (t.left i' : G)⁻¹ * (t.left i : G) =
      (h' : G) * (t.right j' : G) * (t.right j : G)⁻¹ * (h : G)⁻¹ := by
    calc
      _ = (t.left i' : G)⁻¹ * ((t.left i : G) * (h : G) * (t.right j : G)) *
          (t.right j : G)⁻¹ * (h : G)⁻¹ := by group
      _ = _ := by rw [he']; group
  have hi : i = i' := t.left_unique i i' ⟨A.mul_mem (A.inv_mem (t.left i').property) (t.left i).property,
    by rw [hl]; exact B.mul_mem (B.mul_mem (B.mul_mem h'.property.2 (t.right j').property)
        (B.inv_mem (t.right j).property)) (B.inv_mem h.property.2)⟩
  subst i'
  have hh : (h : G) * (t.right j : G) = (h' : G) * (t.right j' : G) := by
    exact mul_left_cancel (by simpa [mul_assoc] using he')
  have hr : (t.right j : G) * (t.right j' : G)⁻¹ = (h : G)⁻¹ * (h' : G) := by
    calc
      _ = (h : G)⁻¹ * ((h : G) * (t.right j : G)) * (t.right j' : G)⁻¹ := by group
      _ = _ := by rw [hh]; group
  have hj : j = j' := t.right_unique j j' ⟨by rw [hr]; exact A.mul_mem (A.inv_mem h.property.1) h'.property.1,
    B.mul_mem (t.right j).property (B.inv_mem (t.right j').property)⟩
  subst j'
  have hhh : h = h' := Subtype.ext (mul_right_cancel hh)
  subst h'
  rfl

theorem output_surjective : Function.Surjective (fun q : I × (A ⊓ B : Subgroup G) × J =>
    outputCoord t q.1 q.2.1 q.2.2) := by
  rintro ⟨c, a, b, hab⟩
  obtain ⟨i,h,ha⟩ := t.left_cover a
  obtain ⟨j,k,hb⟩ := t.right_cover b
  refine ⟨(i,h*k,j), Subtype.ext ?_⟩
  change (t.left i : G) * ((h : G) * (k : G)) * (t.right j : G) = c
  rw [← hab, ha, hb]
  group

noncomputable def outputEquiv : (I × (A ⊓ B : Subgroup G) × J) ≃ ProductSet A B :=
  Equiv.ofBijective _ ⟨output_injective t, output_surjective t⟩

/-- Equality of supports is the coordinatewise tensor factorization:
two independent wires and the multiplication support of the intersection. -/
theorem coefficient_support (i i' : I) (j j' : J)
    (h k m : (A ⊓ B : Subgroup G)) :
    ((leftCoord t i h : G) * (rightCoord t k j : G) =
      (outputCoord t i' m j' : G)) ↔ i = i' ∧ j = j' ∧ h*k = m := by
  constructor
  · intro he
    have he' : outputCoord t i (h*k) j = outputCoord t i' m j' := by
      apply Subtype.ext
      change (t.left i : G) * ((h : G) * (k : G)) * (t.right j : G) = _
      simpa [leftCoord, rightCoord, mul_assoc] using he
    have hq : (i,h*k,j) = (i',m,j') := output_injective t he'
    exact ⟨congrArg Prod.fst hq, congrArg (fun q => q.2.2) hq, congrArg (fun q => q.2.1) hq⟩
  · rintro ⟨rfl,rfl,rfl⟩
    change ((t.left i : G) * (h : G)) * ((k : G) * (t.right j : G)) =
        (t.left i : G) * ((h : G) * (k : G)) * (t.right j : G)
    group

end FiniteGroupTensorGeometry
#print axioms FiniteGroupTensorGeometry.fiberEquiv
#print axioms FiniteGroupTensorGeometry.outputEquiv
#print axioms FiniteGroupTensorGeometry.coefficient_support

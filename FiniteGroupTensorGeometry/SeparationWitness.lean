import FiniteGroupTensorGeometry.CharacterCertificate

/-! Literal permutation witness and finite reachability soundness/completeness.
The ordinary-character reduction theorem is a separate classical input. -/
namespace FiniteGroupTensorGeometry.SeparationWitness

set_option maxRecDepth 8192
set_option maxHeartbeats 0

inductive WordReach {α β : Type} (step : α → β → α) (seed : α)
    (moves : List β) : α → Prop where
  | base : WordReach step seed moves seed
  | next {x : α} {g : β} : WordReach step seed moves x → g ∈ moves →
      WordReach step seed moves (step x g)

def expand {α β : Type} [BEq α] (step : α → β → α) (moves : List β)
    (xs : List α) : List α :=
  (xs ++ xs.flatMap (fun x => moves.map (step x))).eraseDups

def reach {α β : Type} [BEq α] (step : α → β → α) (seed : α)
    (moves : List β) : Nat → List α
  | 0 => [seed]
  | k+1 => expand step moves (reach step seed moves k)

theorem seed_mem {α β : Type} [BEq α] [LawfulBEq α]
    (step : α → β → α) (seed : α) (moves : List β) (k : Nat) :
    seed ∈ reach step seed moves k := by
  induction k with
  | zero => simp [reach]
  | succ k ih => simp [reach, expand, ih]

theorem reach_sound {α β : Type} [BEq α] [LawfulBEq α]
    (step : α → β → α) (seed : α) (moves : List β) (k : Nat)
    (x : α) (hx : x ∈ reach step seed moves k) :
    WordReach step seed moves x := by
  induction k generalizing x with
  | zero =>
    simp [reach] at hx
    subst x
    exact WordReach.base
  | succ k ih =>
    change x ∈ expand step moves (reach step seed moves k) at hx
    simp only [expand, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at hx
    rcases hx with h | ⟨y,hy,g,hg,he⟩
    · exact ih x h
    · rw [← he]
      exact WordReach.next (ih y hy) hg

def closedCheck {α β : Type} [BEq α] (step : α → β → α)
    (moves : List β) (xs : List α) : Bool :=
  xs.all fun x => moves.all fun g => xs.contains (step x g)

theorem reach_exact {α β : Type} [BEq α] [LawfulBEq α]
    (step : α → β → α) (seed : α) (moves : List β) (k : Nat)
    (closed : closedCheck step moves (reach step seed moves k) = true)
    (x : α) : x ∈ reach step seed moves k ↔ WordReach step seed moves x := by
  constructor
  · exact reach_sound step seed moves k x
  · intro h
    induction h with
    | base => exact seed_mem step seed moves k
    | next _ hg ih =>
      exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp closed _ ih) _ hg)

abbrev Perm := List Nat
abbrev T := List Perm

def one (n : Nat) : Perm := List.range n
def mul (p q : Perm) : Perm := q.map fun i => p[i]?.getD p.length
def inv (p : Perm) : Perm := (List.range p.length).map fun i => p.idxOf i
def powPerm (g : Perm) : Nat → Perm
  | 0 => one g.length
  | k+1 => mul (powPerm g k) g

def moves (gs : List Perm) : List Perm := gs ++ gs.map inv
def closure (n : Nat) (gs : List Perm) (k : Nat) : List Perm :=
  reach mul (one n) (moves gs) k

def gsAt (t : T) (i j : Nat) : List Perm := [t[i]?.getD [],t[j]?.getD []]
def pairGroup (n : Nat) (t : T) (i j k : Nat) : List Perm := closure n (gsAt t i j) k
def permValid (n : Nat) (p : Perm) : Bool :=
  (p.length == n) && (p.eraseDups.length == n) && p.all fun i => i < n

def groupCheck (n : Nat) (gs : List Perm) (k : Nat) : Bool :=
  let h := closure n gs k
  gs.all (permValid n) && h.all (permValid n) &&
  (h.eraseDups.length == h.length) && closedCheck mul (moves gs) h

def sameSet (a b : List Perm) : Bool := a.all b.contains && b.all a.contains
def inter (a b : List Perm) : List Perm := a.filter b.contains

def cutBudget (a b : List Perm) : List Nat :=
  let h := inter a b
  let ab := if a.all b.contains || b.all a.contains then max a.length b.length
    else (a.flatMap fun x => b.map (mul x)).eraseDups.length
  [a.length,b.length,h.length,ab]

def cutPairs : List (Nat × Nat × Nat × Nat) := [(0,1,2,3),(0,2,1,3),(0,3,1,2)]
def allBudgets (n : Nat) (t : T) : List (List Nat) :=
  cutPairs.map fun (i,j,k,l) => cutBudget (pairGroup n t i j 10) (pairGroup n t k l 10)

def allChecks (n : Nat) (t : T) : Bool :=
  cutPairs.all fun (i,j,k,l) => groupCheck n (gsAt t i j) 10 && groupCheck n (gsAt t k l) 10

def hurwitzFirst (t : T) : T :=
  let a := t[0]?.getD []
  let b := t[1]?.getD []
  [b,mul (mul (inv b) a) b] ++ t.drop 2

def seed5 : T := [[0,1,4,2,3],[2,4,1,0,3],[0,1,3,2,4],[2,3,4,1,0]]
def end5 : T := [[1,4,2,3,0],[1,3,0,4,2],[0,1,3,2,4],[2,3,4,1,0]]
def seed6 : T := [[4,1,0,3,5,2],[1,2,3,4,5,0],[4,2,1,0,3,5],[2,3,0,1,5,4]]
def end6 : T := [[0,5,2,4,1,3],[4,0,5,1,2,3],[4,2,1,0,3,5],[2,3,0,1,5,4]]

theorem pure_paths :
    hurwitzFirst (hurwitzFirst seed5) = end5 ∧
    hurwitzFirst (hurwitzFirst seed6) = end6 := by decide

theorem product_one :
    seed5.foldl mul (one 5) = one 5 ∧ end5.foldl mul (one 5) = one 5 ∧
    seed6.foldl mul (one 6) = one 6 ∧ end6.foldl mul (one 6) = one 6 := by decide

-- Largest literal group computations use the compiled decision boundary.
theorem complete_pair_closures :
    allChecks 5 seed5 = true ∧ allChecks 5 end5 = true ∧
    allChecks 6 seed6 = true ∧ allChecks 6 end6 = true := by native_decide

theorem equal_budgets :
    allBudgets 5 seed5 = [[60,120,60,120],[6,120,6,120],[120,120,120,120]] ∧
    allBudgets 5 end5 = allBudgets 5 seed5 ∧
    allBudgets 6 seed6 = [[720,72,72,720],[720,120,120,720],[8,720,8,720]] ∧
    allBudgets 6 end6 = allBudgets 6 seed6 := by native_decide

def h5a : List Perm := pairGroup 5 seed5 0 2 3
def h5b : List Perm := pairGroup 5 end5 0 2 3
def h6a : List Perm := pairGroup 6 seed6 0 3 4
def h6b : List Perm := pairGroup 6 end6 0 3 4

theorem small_closed :
    groupCheck 5 (gsAt seed5 0 2) 3 = true ∧ groupCheck 5 (gsAt end5 0 2) 3 = true ∧
    groupCheck 6 (gsAt seed6 0 3) 4 = true ∧ groupCheck 6 (gsAt end6 0 3) 4 = true := by decide

theorem actual_small_intersections :
    sameSet h5a (inter (pairGroup 5 seed5 0 2 10) (pairGroup 5 seed5 1 3 10)) = true ∧
    sameSet h5b (inter (pairGroup 5 end5 0 2 10) (pairGroup 5 end5 1 3 10)) = true ∧
    sameSet h6a (inter (pairGroup 6 seed6 0 3 10) (pairGroup 6 seed6 1 2 10)) = true ∧
    sameSet h6b (inter (pairGroup 6 end6 0 3 10) (pairGroup 6 end6 1 2 10)) = true := by native_decide

def forms (r s : Perm) (m : Nat) : List Perm :=
  (List.range m).flatMap fun i => [powPerm r i,mul (powPerm r i) s]
def normalFormCheck (h : List Perm) (r s : Perm) (m : Nat) (commuting : Bool) : Bool :=
  let f := forms r s m
  (powPerm r m == one r.length) &&
  (List.range (m-1)).all (fun i => powPerm r (i+1) != one r.length) &&
  (s != one s.length) && (mul s s == one s.length) &&
  (if commuting then mul s r == mul r s else mul (mul s r) s == inv r) &&
  (f.eraseDups.length == 2*m) && sameSet f h

theorem small_normal_forms :
    normalFormCheck h5a [0,1,3,4,2] [0,1,2,4,3] 3 false = true ∧
    normalFormCheck h5b [1,4,2,3,0] [0,1,3,2,4] 3 true = true ∧
    normalFormCheck h6a [2,1,5,3,0,4] [0,3,4,1,2,5] 4 false = true ∧
    normalFormCheck h6b [0,4,2,5,3,1] [2,1,0,3,4,5] 4 true = true := by decide

/-- Cross-multiplied rational refinement: z=a/b in (1,2].
At sigma∈(2,3] take z=2^(sigma-2); the other cut moments are
at least 60 (S5) or 72 (S6). No real arithmetic in the finite gate. -/
theorem rational_separation (a b : Nat) (_hb : 0 < b) (h₁ : b < a) (h₂ : a ≤ 2*b) :
    6*b < 2*b+4*a ∧ 2*b+4*a < 60*b ∧
    8*b < 4*b+4*a ∧ 4*b+4*a < 72*b := by omega

-- Binding small group's literal conjugacy partition to a class table.
open FiniteGroupTensorGeometry.CharacterCertificate

def classCheck (h : List Perm) (cs : List (List Perm)) : Bool :=
  let flat := cs.flatten
  sameSet flat h && (flat.eraseDups.length == flat.length) &&
  (cs[0]?.getD [] == [one ((h[0]?.getD []).length)]) &&
  cs.all fun c =>
    !c.isEmpty && sameSet c (h.map fun g => mul (mul g (c[0]?.getD [])) (inv g))

def tableOf (cs : List (List Perm)) : Table :=
  cs.map fun ci => cs.map fun cj => cs.map fun ck =>
    (ci.filter fun a => cj.contains (mul (inv a) (ck[0]?.getD []))).length

def boundCheck (h : List Perm) (cs : List (List Perm)) (blocks : List (Nat × V)) : Bool :=
  classCheck h cs && valid ⟨h.length,tableOf cs,blocks⟩

-- BEGIN GENERATED SMALL CHARACTER CERTIFICATES
-- literal intersection digest 431a4b0f9e75590fa0af2da46b1bb2fdde1b0c2b2443bcac7c5ed1e4d30ca4c2
def classes_h5a : List (List Perm) := [[[0,1,2,3,4]],[[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2]],[[0,1,3,4,2],[0,1,4,2,3]]]
def blocks_h5a : List (Nat × V) := [(1,[851,170,851]),(1,[851,851,851]),(2,[341,0,340])]
theorem bound_h5a : boundCheck h5a classes_h5a blocks_h5a = true := by decide
-- literal intersection digest 29063091d77706b48bfb0c39562f76e0839c27d3b6496acbab86e1fdffcfbef4
def classes_h5b : List (List Perm) := [[[0,1,2,3,4]],[[0,1,3,2,4]],[[1,4,2,3,0]],[[1,4,3,2,0]],[[4,0,2,3,1]],[[4,0,3,2,1]]]
def blocks_h5b : List (Nat × V) := [(1,[851,170,449,572,742,279]),(1,[851,170,742,279,449,572]),(1,[851,170,851,170,851,170]),(1,[851,851,449,449,742,742]),(1,[851,851,742,742,449,449]),(1,[851,851,851,851,851,851])]
theorem bound_h5b : boundCheck h5b classes_h5b blocks_h5b = true := by decide
-- literal intersection digest 228b9232e0a06a43a226e8b67c6941cf782e0ec2e675c87656814a6b01d66346
def classes_h6a : List (List Perm) := [[[0,1,2,3,4,5]],[[0,3,4,1,2,5],[5,3,2,1,4,0]],[[2,1,5,3,0,4],[4,1,0,3,5,2]],[[2,3,0,1,5,4],[4,3,5,1,0,2]],[[5,1,4,3,2,0]]]
def blocks_h6a : List (Nat × V) := [(1,[383,383,383,383,383]),(1,[383,383,638,638,383]),(1,[383,638,383,638,383]),(1,[383,638,638,383,383]),(2,[511,0,0,0,510])]
theorem bound_h6a : boundCheck h6a classes_h6a blocks_h6a = true := by decide
-- literal intersection digest f2e76ae68c864593e749216244628a75baa5349f6dae8d9364803bca835df446
def classes_h6b : List (List Perm) := [[[0,1,2,3,4,5]],[[0,3,2,1,5,4]],[[0,4,2,5,3,1]],[[0,5,2,4,1,3]],[[2,1,0,3,4,5]],[[2,3,0,1,5,4]],[[2,4,0,5,3,1]],[[2,5,0,4,1,3]]]
def blocks_h6b : List (Nat × V) := [(1,[383,383,383,383,383,383,383,383]),(1,[383,383,383,383,638,638,638,638]),(1,[383,383,638,638,383,383,638,638]),(1,[383,383,638,638,638,638,383,383]),(1,[383,638,302,719,383,638,302,719]),(1,[383,638,302,719,638,383,719,302]),(1,[383,638,719,302,383,638,719,302]),(1,[383,638,719,302,638,383,302,719])]
theorem bound_h6b : boundCheck h6b classes_h6b blocks_h6b = true := by decide
-- END GENERATED SMALL CHARACTER CERTIFICATES

end FiniteGroupTensorGeometry.SeparationWitness
#print axioms FiniteGroupTensorGeometry.SeparationWitness.reach_exact
#print axioms FiniteGroupTensorGeometry.SeparationWitness.pure_paths
#print axioms FiniteGroupTensorGeometry.SeparationWitness.complete_pair_closures
#print axioms FiniteGroupTensorGeometry.SeparationWitness.equal_budgets
#print axioms FiniteGroupTensorGeometry.SeparationWitness.actual_small_intersections
#print axioms FiniteGroupTensorGeometry.SeparationWitness.small_normal_forms
#print axioms FiniteGroupTensorGeometry.SeparationWitness.rational_separation
#print axioms FiniteGroupTensorGeometry.SeparationWitness.bound_h5a
#print axioms FiniteGroupTensorGeometry.SeparationWitness.bound_h5b
#print axioms FiniteGroupTensorGeometry.SeparationWitness.bound_h6a
#print axioms FiniteGroupTensorGeometry.SeparationWitness.bound_h6b

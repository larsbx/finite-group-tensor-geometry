import Init

/-! An independently reducible finite witness. The carrier consists of
permutations presented by their three images, indexed from zero. -/
namespace FiniteGroupTensorGeometry.HurwitzS3

abbrev Perm := List Nat
def one : Perm := [0,1,2]
def a : Perm := [0,2,1]
def b : Perm := [1,0,2]
def mul (p q : Perm) : Perm := q.map fun i => p[i]?.getD 3
def all : List Perm := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
def step (generators state : List Perm) : List Perm :=
  (state ++ state.flatMap (fun x => generators.map (mul x))).eraseDups

def reach (generators : List Perm) : Nat → List Perm
  | 0 => [one]
  | k+1 => step generators (reach generators k)

def closure (gs : List Perm) : List Perm := reach gs 6
def inter (x y : List Perm) : Nat := (x.filter fun p => y.contains p).length
def cuts (x y z w : Perm) : List Nat :=
  [inter (closure [x,y]) (closure [z,w]),
   inter (closure [x,z]) (closure [y,w]),
   inter (closure [x,w]) (closure [y,z])]

theorem hurwitz_move : mul b (mul a b) = [2,1,0] := by decide

theorem tuple_products :
    mul (mul (mul a b) b) a = one ∧
    mul (mul (mul b (mul b (mul a b))) b) a = one := by decide

theorem tuple_generation :
    (closure [a,b,b,a]).length = 6 ∧
    (closure [b,mul b (mul a b),b,a]).length = 6 := by decide

theorem cut_change :
    cuts a b b a = [6,6,1] ∧
    cuts b (mul b (mul a b)) b a = [6,2,6] := by decide

/-- Each closure calculation has reached a fixed point and is contained in S3. -/
def fullReplay (gs : List Perm) : Bool :=
   (step gs (closure gs) == closure gs) &&
   (closure gs).all (fun p => all.contains p)

theorem closure_controls :
    ([[a,b],[a,a],[b,b],[b,mul b (mul a b)],
      [mul b (mul a b),a],[mul b (mul a b),b],
      [a,b,b,a],[b,mul b (mul a b),b,a]] : List (List Perm)).all fullReplay = true := by decide

end FiniteGroupTensorGeometry.HurwitzS3

#print axioms FiniteGroupTensorGeometry.HurwitzS3.cut_change
#print axioms FiniteGroupTensorGeometry.HurwitzS3.closure_controls

/-! Finite orbit certificates: paths prove reachability and a closed carrier
proves completeness. Both directions of every Hurwitz move are included. -/

namespace FiniteGroupTensorGeometry.Orbit

def walk {α β : Type} (step : α → β → α) (seed : α) (path : List β) : α :=
  path.foldl step seed

theorem walk_in_carrier {α β : Type} (step : α → β → α) (carrier : List α)
    (moves : List β) (closed : ∀ x, x ∈ carrier → ∀ i, i ∈ moves → step x i ∈ carrier)
    (x : α) (hx : x ∈ carrier) (path : List β)
    (valid : ∀ i, i ∈ path → i ∈ moves) :
    walk step x path ∈ carrier := by
  induction path generalizing x with
  | nil => exact hx
  | cons i is ih =>
    apply ih (step x i)
    · exact closed x hx i (valid i (by simp))
    · intro j hj
      exact valid j (by simp [hj])

/-- For a finite certificate, closure and source-bound paths are sufficient.
No assumption about a solver or the order of its enumeration is required. -/
theorem certificate_exact {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (step : α → β → α) (seed : α) (moves : List β) (cert : List (α × List β))
    (seedMem : seed ∈ cert.map Prod.fst)
    (closeCheck : (cert.map Prod.fst).all (fun x =>
      moves.all fun i => (cert.map Prod.fst).contains (step x i)) = true)
    (pathCheck : cert.all (fun q =>
      (walk step seed q.2 == q.1) && q.2.all moves.contains) = true)
    (x : α) :
    x ∈ cert.map Prod.fst ↔ ∃ path : List β,
      (∀ i, i ∈ path → i ∈ moves) ∧ walk step seed path = x := by
  constructor
  · intro hx
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hx
    have hc := List.all_eq_true.mp pathCheck q hq
    have hleft := (Bool.and_eq_true_iff.mp hc).1
    have hright := (Bool.and_eq_true_iff.mp hc).2
    refine ⟨q.2, ?_, ?_⟩
    · intro i hi
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hright i hi)
    · exact (beq_iff_eq.mp hleft).trans he
  · rintro ⟨path,hvalid,he⟩
    rw [← he]
    apply walk_in_carrier step (cert.map Prod.fst) moves _ seed seedMem path hvalid
    intro y hy i hi
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp closeCheck y hy) i hi)

end FiniteGroupTensorGeometry.Orbit

namespace FiniteGroupTensorGeometry.HurwitzS3
open FiniteGroupTensorGeometry.Orbit

abbrev T := List Perm
def seed : T := [a,b,b,a]
def inverse (p : Perm) : Perm := [0,1,2].map (fun i => p.idxOf i)
def move (t : T) (m : Nat) : T :=
  let i := m / 2
  let p := t[i]?.getD one
  let q := t[i+1]?.getD one
  let middle := if m % 2 == 0 then [q,mul (mul (inverse q) p) q]
    else [mul (mul p q) (inverse p),p]
  t.take i ++ middle ++ t.drop (i+2)

def moves : List Nat := [0,1,2,3,4,5]

def certificate : List (T × List Nat) := [
  ([[0, 2, 1], [1, 0, 2], [1, 0, 2], [0, 2, 1]], []),
  ([[1, 0, 2], [2, 1, 0], [1, 0, 2], [0, 2, 1]], [0]),
  ([[2, 1, 0], [0, 2, 1], [1, 0, 2], [0, 2, 1]], [1]),
  ([[0, 2, 1], [1, 0, 2], [0, 2, 1], [2, 1, 0]], [4]),
  ([[0, 2, 1], [1, 0, 2], [2, 1, 0], [1, 0, 2]], [5]),
  ([[1, 0, 2], [1, 0, 2], [0, 2, 1], [0, 2, 1]], [0, 2]),
  ([[1, 0, 2], [0, 2, 1], [2, 1, 0], [0, 2, 1]], [0, 3]),
  ([[1, 0, 2], [2, 1, 0], [0, 2, 1], [2, 1, 0]], [0, 4]),
  ([[1, 0, 2], [2, 1, 0], [2, 1, 0], [1, 0, 2]], [0, 5]),
  ([[2, 1, 0], [1, 0, 2], [2, 1, 0], [0, 2, 1]], [1, 2]),
  ([[2, 1, 0], [2, 1, 0], [0, 2, 1], [0, 2, 1]], [1, 3]),
  ([[2, 1, 0], [0, 2, 1], [0, 2, 1], [2, 1, 0]], [1, 4]),
  ([[2, 1, 0], [0, 2, 1], [2, 1, 0], [1, 0, 2]], [1, 5]),
  ([[0, 2, 1], [0, 2, 1], [2, 1, 0], [2, 1, 0]], [4, 2]),
  ([[0, 2, 1], [2, 1, 0], [1, 0, 2], [2, 1, 0]], [4, 3]),
  ([[0, 2, 1], [2, 1, 0], [0, 2, 1], [1, 0, 2]], [5, 2]),
  ([[0, 2, 1], [0, 2, 1], [1, 0, 2], [1, 0, 2]], [5, 3]),
  ([[0, 2, 1], [2, 1, 0], [2, 1, 0], [0, 2, 1]], [0, 3, 0]),
  ([[1, 0, 2], [0, 2, 1], [0, 2, 1], [1, 0, 2]], [0, 3, 4]),
  ([[1, 0, 2], [0, 2, 1], [1, 0, 2], [2, 1, 0]], [0, 3, 5]),
  ([[1, 0, 2], [1, 0, 2], [2, 1, 0], [2, 1, 0]], [0, 4, 3]),
  ([[2, 1, 0], [1, 0, 2], [0, 2, 1], [1, 0, 2]], [1, 2, 4]),
  ([[2, 1, 0], [1, 0, 2], [1, 0, 2], [2, 1, 0]], [1, 2, 5]),
  ([[2, 1, 0], [2, 1, 0], [1, 0, 2], [1, 0, 2]], [1, 5, 2])
]

def carrier : List T := certificate.map Prod.fst

theorem orbit_seed : seed ∈ carrier := by decide
theorem orbit_closed : carrier.all (fun t => moves.all fun m =>
    carrier.contains (move t m)) = true := by decide
theorem orbit_paths : certificate.all (fun q =>
    (walk move seed q.2 == q.1) && q.2.all moves.contains) = true := by decide

theorem orbit_exact (t : T) :
    t ∈ carrier ↔ ∃ path : List Nat, (∀ i, i ∈ path → i ∈ moves) ∧
        walk move seed path = t :=
  certificate_exact move seed moves certificate orbit_seed orbit_closed orbit_paths t

theorem orbit_size : carrier.eraseDups.length = 24 := by decide

def cutList (t : T) : List Nat := cuts (t[0]?.getD one) (t[1]?.getD one)
  (t[2]?.getD one) (t[3]?.getD one)
def hasOne (t : T) : Bool := (cutList t).contains 1
def hasTwo (t : T) : Bool := (cutList t).contains 2

theorem orbit_cut_classes :
    (carrier.filter hasOne).length = 12 ∧
    (carrier.filter hasTwo).length = 12 ∧
    carrier.all (fun t => (hasOne t && !hasTwo t) || (hasTwo t && !hasOne t)) = true := by decide

theorem distinct_carrier : carrier.eraseDups = carrier := by decide

theorem exact_cut_shape :
    carrier.all (fun t => (cutList t).count 6 == 2) = true := by decide

theorem inverse_move_controls :
    carrier.all (fun t => moves.all (fun m =>
      move (move t m) (if m % 2 == 0 then m+1 else m-1) == t)) = true := by decide

theorem carrier_tuple_controls :
    carrier.all (fun t =>
      (t.length == 4) && t.all (fun p => all.contains p && mul p p == one && !(p == one)) &&
      t.foldl mul one == one && (closure t).length == 6) = true := by decide

end FiniteGroupTensorGeometry.HurwitzS3
#print axioms FiniteGroupTensorGeometry.Orbit.certificate_exact
#print axioms FiniteGroupTensorGeometry.HurwitzS3.orbit_exact
#print axioms FiniteGroupTensorGeometry.HurwitzS3.orbit_cut_classes

#print axioms FiniteGroupTensorGeometry.HurwitzS3.exact_cut_shape
#print axioms FiniteGroupTensorGeometry.HurwitzS3.inverse_move_controls
#print axioms FiniteGroupTensorGeometry.HurwitzS3.carrier_tuple_controls

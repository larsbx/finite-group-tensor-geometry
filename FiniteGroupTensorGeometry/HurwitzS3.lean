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

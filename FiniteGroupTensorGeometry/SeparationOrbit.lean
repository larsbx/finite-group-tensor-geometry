import FiniteGroupTensorGeometry.SeparationWitness

namespace FiniteGroupTensorGeometry.SeparationOrbit
open FiniteGroupTensorGeometry.SeparationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev Edge := Nat × Perm
abbrev Edges := List (List Edge)
abbrev Words := List (List Nat)

def move (_n : Nat) (t : T) (m : Nat) : T :=
  let i := m/2
  let a := t[i]?.getD []
  let b := t[i+1]?.getD []
  let middle := if m%2 == 0 then [b,mul (mul (inv b) a) b] else [mul (mul a b) (inv a),a]
  t.take i ++ middle ++ t.drop (i+2)

def action (n : Nat) (t : T) (w : List Nat) : T := w.foldl (move n) t
def conj (q : Perm) (t : T) : T := t.map fun x => mul (mul q x) (inv q)

def tupleValid (n : Nat) (t : T) : Bool :=
  (t.length == 4) && t.all (permValid n) && (t.foldl mul (one n) == one n)

def edgeCheck (n : Nat) (states : List T) (words : Words) (edges : Edges) : Bool :=
  (states.length == edges.length) && (states.eraseDups.length == states.length) &&
  states.all (tupleValid n) &&
  words.all (fun w => w.all fun m => m < 6) &&
  (states.zip edges).all fun (t,row) =>
    (row.length == words.length) && (words.zip row).all fun (w,j,q) =>
      (j < states.length) && permValid n q &&
      (conj q (action n t w) == states[j]?.getD [])

def graphStep (edges : Edges) (i m : Nat) : Nat :=
  ((edges[i]?.getD [])[m]?.getD (edges.length,[])).1

def carrier (edges : Edges) (words : Words) (fuel : Nat) : List Nat :=
  reach (graphStep edges) 0 (List.range words.length) fuel

def graphCheck (edges : Edges) (words : Words) (fuel : Nat) : Bool :=
  let xs := carrier edges words fuel
  (List.range edges.length).all xs.contains &&
  xs.all (List.range edges.length).contains &&
  closedCheck (graphStep edges) (List.range words.length) xs

/-- Reachability of every listed state under the certified graph's move words. -/
theorem graph_exact (edges : Edges) (words : Words) (fuel : Nat)
    (h : graphCheck edges words fuel = true) (i : Nat) :
    i ∈ List.range edges.length ↔
    WordReach (graphStep edges) 0 (List.range words.length) i := by
  change ((_ && _) && _) = true at h
  have hp := Bool.and_eq_true_iff.mp h
  have hs := Bool.and_eq_true_iff.mp hp.1
  have hc := reach_exact (graphStep edges) 0 (List.range words.length) fuel hp.2 i
  constructor
  · intro hi
    exact hc.mp (List.contains_iff_mem.mp (List.all_eq_true.mp hs.1 i hi))
  · intro hi
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hs.2 i (hc.mpr hi))

end FiniteGroupTensorGeometry.SeparationOrbit
#print axioms FiniteGroupTensorGeometry.SeparationOrbit.graph_exact

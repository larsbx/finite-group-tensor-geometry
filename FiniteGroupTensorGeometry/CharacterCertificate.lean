import Init

/-! Exact finite arithmetic checker for orthogonal primitive-idempotent
candidates in an explicit class multiplication table. The input table's
binding to a group's conjugacy classes is a separate checker obligation. -/
namespace FiniteGroupTensorGeometry.CharacterCertificate
set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev V := List Nat
abbrev Table := List (List V)
def p : Nat := 1021

def dim (t : Table) : Nat := t.length
def unit (k : Nat) : V := 1 :: List.replicate (k-1) 0
def zero (k : Nat) : V := List.replicate k 0
def plus (k : Nat) (a b : V) : V :=
  (List.range k).map fun i => (a[i]?.getD 0 + b[i]?.getD 0) % p

def mul (t : Table) (a b : V) : V :=
  (t.zip a).foldl (fun acc (row,x) =>
    if x == 0 then acc else
      (row.zip b).foldl (fun s (v,y) =>
        if y == 0 then s else List.zipWith (fun u z => (u+x*y*z)%p) s v) acc)
    (zero (dim t))

structure Cert where
  order : Nat
  table : Table
  blocks : List (Nat × V)

def degreeList (c : Cert) : List Nat := c.blocks.map Prod.fst
def squareSum (c : Cert) : Nat := (degreeList c).foldl (fun s d => s + d*d) 0
def blockCheck (c : Cert) (q : Nat × V) : Bool :=
  let d := q.1; let e := q.2; let k := dim c.table
  (d > 0) && (e.length == k) && e.all (fun a => a < p) &&
  (d*d == (c.order * e[0]?.getD 0) % p) && (d*d <= c.order) &&
  (mul c.table e e == e)

def orthogonal (t : Table) : List (Nat × V) → Bool
  | [] => true
  | q::qs => qs.all (fun r => mul t q.2 r.2 == zero (dim t)) && orthogonal t qs

def valid (c : Cert) : Bool :=
  let k := dim c.table
  (c.order > 0) && (c.order < p) && (k > 0) &&
  c.table.all (fun row => (row.length == k) && row.all (fun v => v.length == k)) &&
  (c.blocks.length == k) && c.blocks.all (blockCheck c) &&
  orthogonal c.table c.blocks &&
  (c.blocks.foldl (fun s b => plus k s b.2) (zero k) == unit k) &&
  (squareSum c == c.order)

/-- Equality of residues identifies the original integer below the prime.
This lemma isolates why the finite field cannot alias genuine block sizes. -/
theorem trace_lift (a b : Nat) (ha : a < p) (hb : b < p)
    (h : a % p = b % p) : a = b := by
  simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

theorem field_constants :
    (List.range 1019).all (fun i => 1021 % (i+2) != 0) = true ∧
    (110^60 % 1021 = 1) ∧
    (110^30 % 1021 ≠ 1) ∧ (110^20 % 1021 ≠ 1) ∧ (110^12 % 1021 ≠ 1) := by decide

def sameOrderUnique (cs : List Cert) : Bool :=
  cs.all fun a => cs.all fun b =>
    !(a.order == b.order) || degreeList a == degreeList b

end FiniteGroupTensorGeometry.CharacterCertificate

#print axioms FiniteGroupTensorGeometry.CharacterCertificate.trace_lift
#print axioms FiniteGroupTensorGeometry.CharacterCertificate.field_constants

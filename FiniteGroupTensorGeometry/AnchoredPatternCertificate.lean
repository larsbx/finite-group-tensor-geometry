import FiniteGroupTensorGeometry.TailDominance
import FiniteGroupTensorGeometry.SeparationOrbit

namespace FiniteGroupTensorGeometry.AnchoredPatternCertificate

open FiniteGroupTensorGeometry.TailDominance
open FiniteGroupTensorGeometry.SeparationOrbit
open FiniteGroupTensorGeometry.SeparationWitness (Perm T permValid)

def positionMove (t : List Nat) (m : Nat) : List Nat :=
  let i := m/2
  t.take i ++ [t[i+1]?.getD 4,t[i]?.getD 4] ++ t.drop (i+2)

structure Witness where
  n : Nat
  before : T
  after : T
  word : List Nat
  conjugator : Perm
  budget : List (List Nat)
  afterBudget : List (List Nat)
  beforeDegrees : List (List Nat)
  afterDegrees : List (List Nat)
  kind : Nat
  selected : Nat

def cutOrders (b : List (List Nat)) : List Nat := b.map fun r => r[2]?.getD 0

def witnessCheck (w : Witness) : Bool :=
  tupleValid w.n w.before && tupleValid w.n w.after && (w.before != w.after) &&
  w.word.all (fun m => m<6) &&
  (w.word.foldl positionMove [0,1,2,3] == [0,1,2,3]) &&
  permValid w.n w.conjugator &&
  (conj w.conjugator (action w.n w.before w.word) == w.after) &&
  (w.budget.length == 3) && w.budget.all (fun b => b.length == 4) &&
  (w.budget == w.afterBudget) &&
  (w.beforeDegrees.map (fun ds => sumPower ds 2) == cutOrders w.budget) &&
  (w.afterDegrees.map (fun ds => sumPower ds 2) == cutOrders w.budget) &&
  (w.beforeDegrees != w.afterDegrees) &&
  (if w.kind == 3 then
    criterionCheck ⟨cutOrders w.budget,w.beforeDegrees,w.afterDegrees,w.selected⟩
   else w.kind == 1 || w.kind == 2)

-- The summary counts are a separate finite statement about committed census
-- metadata, not a Lean proof that every tuple has been enumerated.
structure Stat where
  states : Nat
  parity : Nat
  pureKind : Nat
  colouredKind : Nat
  pureComponents : List Nat
  colouredComponents : List Nat

def countPatterns (ss : List Stat) (coloured : Bool) (kind : Nat) : Nat :=
  (ss.filter fun s => s.states>0 && (if coloured then s.colouredKind else s.pureKind)==kind).length

def componentCounts (ss : List Stat) (coloured : Bool) : List Nat :=
  (List.range 4).map fun k => ss.foldl (fun total s =>
    total+(if coloured then s.colouredComponents else s.pureComponents)[k]?.getD 0) 0

def classCount (ss : List Stat) : Nat := (ss.filter fun s => s.states>0).length
def stateCount (ss : List Stat) : Nat := ss.foldl (fun total s => total+s.states) 0
def parityCount (ss : List Stat) : Nat := ss.foldl (fun total s => total+s.parity) 0

structure PairEvidence where
  budget : List (List Nat)
  before : List (List Nat)
  after : List (List Nat)
  selected : Nat
  kind : Nat

/-- Secondary pairs in this census have the same unique minimum: abelian
constant moment, or S3 with other orders at least eight. The latter uses
the exact half-power gap lemma plus the imported omega < 5/2 bound. -/
def pairCheck (w : PairEvidence) : Bool :=
  let orders := cutOrders w.budget
  let k := w.selected
  let a := w.before[k]?.getD []
  let b := w.after[k]?.getD []
  let m := orders[k]?.getD 0
  let others := (orders.zipIdx).filterMap fun (v,i) => if i==k then none else some v
  (w.budget.length == 3) && w.budget.all (fun r => r.length == 4) &&
  (w.before.map (fun ds => sumPower ds 2) == orders) &&
  (w.after.map (fun ds => sumPower ds 2) == orders) &&
  (w.before != w.after) && (k<3) && (m>0) &&
  (w.before++w.after).all (fun ds => ds.all (fun d => d>0)) &&
  others.all (fun m' => m<m') &&
  (if w.kind == 3 then criterionCheck ⟨orders,w.before,w.after,k⟩
   else (w.kind == 1) && (a==b) &&
     (a.all (fun d => d==1) || ((a==[1,1,2]) && others.all (fun m' => 8≤m'))))

end FiniteGroupTensorGeometry.AnchoredPatternCertificate

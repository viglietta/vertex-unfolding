import VertexDecision.UniversalRunCounts
import VertexDecision.UniversalRunShapes

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Universal

namespace VertexMachine.UniversalRun
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word}

open VertexDecision.Tilt VertexDecision.Ten VertexDecision.Universal.Stock
open Param (constant negQ)
variable {L : A → ℚ} {m i : A → ℕ}

def xy (p : P2) := pairWords (ratWord p.1) (ratWord p.2)
def outline (l : List P2) := encodeList (l.map xy)

abbrev ReadPoint (w : A → Word) (p : A → P2) := Fast w fun x => xy (p x)

theorem largeT (h : Qval w L) : Qval w fun x => large (L x) :=
  divQ (subQ (constant (23/20)) (divQ (constant (17/10)) h))
    (addQ (mulQ (constant 2) h) (constant 2))

theorem smallT (h : Qval w L) : Qval w fun x => small (L x) :=
  divQ (subQ (constant (37/20)) (divQ (constant (11/10)) h)) (addQ h (constant 2))

theorem slopeT (h : Qval w L) (j : Bool) : Qval w fun x => Stock.slope (L x) j := by
  cases j
  · exact largeT h
  exact smallT h

theorem shiftedT {n : ℕ} (M : Fin n → Shape.Data) (h : Qval w L) (i : Fin n) :
    ReadPoint w fun x => shifted M (L x) i := by
  exact (constant ((M i).1/1000000000)).pair
    (divQ (addQ (constant (M i).2.1) (mulQ h (constant (M i).2.2))) (constant 1000000000))

theorem socketT {r q : A → ℚ} (h : Qval w L) (a : Qval w r) (b : Qval w q) (i : Fin 10) :
    ReadPoint w fun x => socket (L x) (r x) (q x) i := by
  have neg := mulQ (constant (-2)) h
  have pos := mulQ (constant 2) h
  have low := mulQ (constant (-5/2)) h
  have half := mulQ (constant (3/2)) a
  have other := mulQ (constant (3/2)) b
  have A := mulQ neg a
  have B := mulQ (negQ h) b
  have C := addQ low (mulQ h b)
  have D := addQ low (mulQ pos a)
  have n := subQ neg (constant 1)
  have s := addQ h (constant 1)
  fin_cases i
  · exact n.pair (subQ A half)
  · exact neg.pair A
  · exact (constant 0).pair (constant 0)
  · exact h.pair B
  · exact s.pair (subQ B other)
  · exact s.pair (addQ C other)
  · exact h.pair C
  · exact (constant 0).pair low
  · exact neg.pair D
  · exact n.pair (addQ D half)

theorem baseT (h : Qval w L) (i : Fin 10) : ReadPoint w fun x => base (L x) i :=
  socketT h (largeT h) (smallT h) i

theorem endT (h : Qval w L) (j : Bool) (i : Fin 10) :
    ReadPoint w fun x => endFace (L x) j i := by
  have a : Qval w fun x => (base (L x) i).1 := left (baseT h i)
  have b : Qval w fun x => (base (L x) i).2 := right (baseT h i)
  cases j
  · have t := mulQ (constant 2) h
    exact (addQ a t).pair (addQ b (mulQ t (largeT h)))
  exact (subQ h a).pair (addQ b (mulQ h (smallT h)))

theorem fixedT {X : Type} (s : List X) (p : A → X → P2)
    (e : ∀ i, ReadPoint w fun x => p x i) :
    Fast w fun x => outline (s.map (p x)) := by
  induction s with
  | nil => exact Fast.const []
  | cons i l ih => exact (e i).pair ih

theorem pinT (h : Qval w L) (b : Len w m) (k : Len w i) (j : Bool) :
    ReadPoint w fun x => attachment (L x) j (m x) (i x) := by
  have p := (constant 3).pair (mulQ (constant (-2)) (slopeT h j))
  have q : Fast w fun _ => xy (18749/6250,1/100) := Fast.const _
  have r : Fast w fun _ => xy (3,3/500) := Fast.const _
  refine ((eqNat k (b.add (Len.const 2))).branch p
    ((eqNat k (b.add (Len.const 1))).branch q r)).change fun x => ?_
  simp only [attachment,decide_eq_true_eq]
  split_ifs <;> rfl

theorem polygonT (h : Qval w L) (b : Len w m) (k : Len w i) (j : Bool) :
    Fast w fun x => outline (polygon (L x) j (m x) (i x)) := by
  have last := fixedT (List.finRange 10) (fun x => endFace (L x) j) (endT h j)
  have v := fixedT (List.finRange 8) (fun x => shifted Shape.Vdata (Stock.slope (L x) j))
    (shiftedT _ (slopeT h j))
  have u := fixedT (List.finRange 9) (fun x => shifted Shape.Udata (Stock.slope (L x) j))
    (shiftedT _ (slopeT h j))
  have a : Fast w fun _ => outline ((List.finRange 8).map lead) := Fast.const _
  refine ((eqNat k (b.add (Len.const 3))).branch last
    ((eqNat k (b.add (Len.const 2))).branch v
    ((eqNat k (b.add (Len.const 1))).branch u a))).change fun x => ?_
  simp only [polygon,decide_eq_true_eq]
  split_ifs <;> rfl

end
end VertexMachine.UniversalRun


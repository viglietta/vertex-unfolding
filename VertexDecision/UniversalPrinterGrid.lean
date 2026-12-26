import VertexDecision.UniversalPrinterBase
import VertexDecision.UniversalTrunkPins

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board
open VertexDecision.Scan

namespace VertexDecision.Universal.Printer
open VertexDecision.Universal.Lattice Lattice.Time Trace Trace.Build Wire
open VertexDecision.Array (Equation)
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {hu : ∀ x, 0 < u x} {i j n m : A → ℕ} {x y : A → XY}
  {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

def idx : Node → ℕ
  | .main i _ | .aux i _ => i

def auxiliary : Node → Bool
  | .main _ _ => false
  | .aux _ _ => true

theorem nodeT {a : A → Node} (p : Fast w (fun x => nodeWord (a x))) :
    Point w fun x => anchor ((a x).origin 160) := by
  have b : Bit w (fun x => auxiliary (a x)) := p.sign.change fun x => by dsimp only; cases a x <;> rfl
  have q : Fast w fun x => numberPair (idx (a x)) (a x).row :=
    p.tail.change fun x => by cases a x <;> rfl
  have r : Len w (fun x => idx (a x)) := left q
  have s : Len w (fun x => (a x).row) := right q
  have y := Time.xyT (times (Time.fixed 20480) (fromNat (Param.castQ r)))
    (times (Time.fixed 20480) (fromNat (Param.castQ s)))
  have k := Point.table ((Small.bit b).map fun t => if t then ((20480,10240):XY) else 0)
  apply (y.add k).change
  intro x
  cases a x <;> ext <;> simp [idx,auxiliary,anchor,Node.origin,Node.col,Node.row,Node.Y] <;> ring

variable {g : ∀ i, GridPieces (n i)}

theorem gridT (h : Fast w (fun i => gridCode (g i))) :
    Point w fun i => Trunk.place (g i) := by
  have a := nodeT (nodeRead (b:=fun i => (g i).1) (left h))
  have b := Point.table (rel_small (b:=fun i => (g i).2) (right h))
  exact (b.add a).change fun i => sub_add_cancel _ _

theorem side_ok {m n : ℕ} (Q : Fin m → Equation (Fin n))
    (g : GridPieces (n+3*m)) (a : Pt) :
    bonded Q (node g.1) (Trunk.place g) a = decide (Trunk.sides (Trunk.mouths Q) g a) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [bonded,Bool.or_eq_true,linked_eq,List.any_eq_true,(taps Q).all,true_and,
    decide_eq_true_eq,Trunk.sides,Trunk.mouths]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨t,_,p,q⟩
    exact ⟨t,Trunk.place_inj (show Trunk.place g = Trunk.place t.host from p),q⟩
  rintro ⟨t,rfl,rfl⟩
  exact ⟨t,t.owner_eq,rfl,rfl⟩

theorem gridCornersT (h : EquationTime w Q) {r : B → A} (hw : Fast v fun i => w (r i))
    {g : ∀ i, GridPieces (n (r i)+3*m (r i))} {z : B → ℤ}
    (k : Zval v z) (p : Fast v fun i => gridCode (g i)) :
    Fast v fun i => points ((backbone (z i) (Q (r i))).corners (.inl (g i))) := by
  apply tileT (f:=fun i => Trunk.sides (Trunk.mouths (Q (r i))) (g i)) k (gridT p)
  intro a
  have y := nodeRead (b:=fun i => (g i).1) (left p)
  have b := rel_small (b:=fun i => (g i).2) (right p)
  have c : Small v fun i => delta (node (g i).1) (Trunk.place (g i)+a) :=
    (b.map (·+a)).change fun i => by simp only [rel,delta,Trunk.place]; abel
  exact (smallBond h hw y (a:=fun i => Trunk.place (g i)) b c).change fun i => side_ok _ _ _

end
end VertexDecision.Universal.Printer

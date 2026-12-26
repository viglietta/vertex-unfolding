import VertexDecision.LibraryData
import VertexMachine.BoardTerminals

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.Trace VertexDecision.Trace.Build VertexDecision.Scan

namespace VertexMachine.Board
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {n m : A → ℕ} {u : B → Word}

attribute [local instance] Atlas.finiteFlags

section
variable {m n : ℕ} (Q : Fin m → Equation (Fin n))

def joint (l : Bool) (e : Edges Q) : Word :=
  if l then pairWords (false :: mainCode (leftEnd Q e)) (Source.field (leftFlag Q e).flag)
  else pairWords (false :: mainCode (rightEnd Q e)) (Source.field (rightFlag Q e).flag)

abbrev dart (l : Bool) (e : (boards Q).Arm) :
    (boards Q).Arm ⊕ (boards Q).Arm := if l then .inl e else .inr e

def junction (l : Bool) (e : (boards Q).Arm) :=
  pairWords (panelCode ((printKit Q).graph.endAt (dart Q l e)))
    (Source.field (Atlas.socketAt Q (dart Q l e)))

theorem joint_junction (l : Bool) (e : Edges Q) :
    joint Q l e = junction Q l (.inl e) := by cases l <;> rfl

end

variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

theorem jointRead (h : Len w (fun x => n x + 3*m x)) {e : ∀ x, Edges (Q x)}
    (p : Fast w (fun x => edgeCode (e x))) (l : Bool) : Fast w (fun x => joint (Q x) l (e x)) := by
  apply bySum (i:=e) (c:=fun _ => latticeCode) (d:=fun _ => sum twigCode pivots)
    (f:=fun x i => joint (Q x) l i) p
  · intro B u r v hw hv
    obtain ⟨a,b,c,d⟩ := latticeRead (h.via r hw) hv
    cases l
    · exact ((Fast.const [false,false]).cat b).pair
        (d.post (fun z => Source.field (Socket.face z).flag))
    · exact ((Fast.const [false,false]).cat a).pair
        (c.post (fun z => Source.field (Socket.face z).flag))
  · intro B u r v _ hv
    apply bySum (i:=v) (c:=fun _ => twigCode) (d:=fun _ => pivots)
      (f:=fun x i => joint (Q (r x)) l (.inr i)) hv
    · intro C y j i _ hi
      obtain ⟨a,b,c⟩ := twigRead hi
      cases l
      · exact ((Fast.const [false,true]).cat hi).pair (c.post (fun z => Source.field z.flag))
      · exact ((Fast.const [false]).cat a).pair (b.post (fun z => Source.field z.flag))
    · intro C y j i _ hi
      have g := tiedRead (Q:=fun x => Q (r (j x))) hi l
      cases l <;> exact ((Fast.const [false,true]).cat g).pair (Fast.const (Source.field Flag.tail))

theorem junctionRead (h : Len w (fun x => n x + 3*m x)) {e : ∀ x, (boards (Q x)).Arm}
    (p : Fast w (fun x => armCode (e x))) (l : Bool) :
    Fast w (fun x => junction (Q x) l (e x)) := by
  apply bySum (i:=e) (c:=fun _ => edgeCode) (d:=fun _ => markCode)
    (f:=fun x i => junction (Q x) l i) p
  · intro B u r v hw hv
    exact (jointRead (h.via r hw) hv l).change fun x => joint_junction _ _ _
  · intro B u r v _ hv
    have a := fieldSmall (f:=fun x => (v x).val.2.1) (left (right hv))
    have b := Small.bit (f:=fun x => (v x).val.2.2) (right (right hv))
    cases l
    · exact ((Fast.const [true]).cat hv).pair (Fast.const (Source.field Flag.tip))
    · exact ((Fast.const [false]).cat (left hv)).pair ((a.prod b).post
        (fun z => Source.field (if z.2 then Flag.long z.1 else Flag.short z.1)))

theorem flagRead (h : EquationTime w Q) {r : B → A} (hw : Fast u (fun x => w (r x)))
    {e : ∀ x, (boards (Q (r x))).Arm} (p : Fast u (fun x => armCode (e x))) (l : Bool) :
    Fast u (fun x => flagCode ((printKit (Q (r x))).pin (dart (Q (r x)) l (e x)))) := by
  have f := junctionRead ((dim h).via r hw) p l
  have q : Fast u (fun x => panelCode ((printKit (Q (r x))).graph.endAt
      (dart (Q (r x)) l (e x)))) := left f
  have m := panelRead h hw q
  have s := fieldSmall (f:=fun x => Atlas.socketAt (Q (r x)) (dart (Q (r x)) l (e x))) (right f)
  have g := (m.prod s).post (fun z => key (Atlas.glue.stamp z.1 z.2))
  have z : Fast u (fun x => key (Atlas.key (Q (r x)) ((printKit (Q (r x))).pin
      (dart (Q (r x)) l (e x))))) := g.change fun x =>
        congrArg key (Atlas.stamp_eq (Q (r x)) _)
  exact q.pair z

end
end VertexMachine.Board

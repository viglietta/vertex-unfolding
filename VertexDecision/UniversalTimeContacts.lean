import VertexMachine.Upper
import VertexDecision.PolicyBinary

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR ContactOptions.Printer

namespace VertexMachine.Universal
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {f v : A → ℕ}
  {a : (x : A) → Indexed (f x) (v x)}
  {i j : (x : A) → Fin (v x)} {g h l : (x : A) → Fin (f x)}

abbrev coord (f v : A → ℕ) (x : A) (t : ContactOptions.Printer.Vars (Fin (f x)) (Fin (v x))) :=
  (PolicyPrint.indexBase (f x) (v x) t).val

abbrev reserveId (f v : A → ℕ) (x : A) (t : PolicyPrint.Vars (Fin (f x)) (Fin (v x))) :=
  (PolicyPrint.index (f x) (v x) t).val

theorem totalBase (s : Access w a) :
    Len w fun x => PolicyPrint.reserve (f x) (v x) := by
  have pairs := s.faces.mul s.faces
  have slots := pairs.add ((s.faces.mul s.verts).add (s.faces.mul (s.faces.mul s.verts)))
  exact (allVars s).add (s.faces.add (pairs.add (slots.mul (Len.const 3))))

theorem totalSlots (s : Access w a) :
    Len w fun x => PolicyPrint.slots (f x) (v x) :=
  (totalBase s).add ((s.faces.mul s.verts).add s.faces)

theorem heightT (s : Access w a) (p : Ix w g) :
    ExprTime w (coord f v) fun x => height (g x) := by
  unfold height
  apply varT
  exact (allVars s).add p

theorem flagT (s : Access w a) (p : Ix w g) (q : Ix w h) :
    ExprTime w (coord f v) fun x => flag (g x) (h x) := by
  unfold flag
  apply varT
  exact (allVars s).add (s.faces.add (q.add (s.faces.mul p)))

theorem yesT (s : Access w a) (p : Ix w g) (q : Ix w h) :
    ClauseTime w (coord f v) fun x => yes (g x) (h x) :=
  ltT (intT (i:=fun _ => 0) (Fast.const _)) (flagT s p q)

theorem noT (s : Access w a) (p : Ix w g) (q : Ix w h) :
    ClauseTime w (coord f v) fun x => no (g x) (h x) :=
  leT (flagT s p q) (intT (i:=fun _ => 0) (Fast.const _))

theorem equalT (s : Access w a) (p : Ix w g) (q : Ix w h) (k : Ix w i) :
    ClauseTime w (coord f v) fun x => ContactOptions.Printer.equal (g x) (h x) (i x) := by
  unfold ContactOptions.Printer.equal
  apply andT
  · apply eqT
    · exact xyT s p k false
    exact xyT s q k false
  · apply eqT
    · exact xyT s p k true
    exact xyT s q k true

theorem othersT (s : Access w a) (p : Ix w g) (k : Ix w i) :
    Indices w fun x => others (a x).row (g x) (i x) :=
  Rows.filter (s.atRow p) (d:=fun x z => decide (z ≠ i x))
    (fun t z e r => diffIx (i:=z) r (extend k t e))

theorem nonemptyT {l : (x : A) → List (Fin (v x))} (s : Indices w l) :
    Bit w fun x => decide (l x ≠ []) := by
  refine (bneg (eqNat (Rows.size s) (Len.const 0))).change fun x => ?_
  simp

variable {b : (x : A) → Slot (Fin (f x)) (Fin (v x))}

abbrev SlotTime (w : A → Word) {f v : A → ℕ}
    (b : (x : A) → Slot (Fin (f x)) (Fin (v x))) :=
  Len w fun x => (PolicyPrint.indexAxes (f x) (v x) (b x)).val

theorem rowT (s : Access w a) (m : SlotTime w b) (k : Fin 3) :
    ExprTime w (coord f v) fun x => .var (.inr (.inr (.inr (b x,k)))) := by
  apply varT
  exact (allVars s).add (s.faces.add ((s.faces.mul s.faces).add
    ((Len.const k.val).add ((Len.const 3).mul m))))

theorem projectT (s : Access w a) (m : SlotTime w b) (p : Ix w g) (k : Ix w i) :
    ExprTime w (coord f v) fun x => project (b x) (g x) (i x) := by
  unfold project
  apply addT
  · apply mulT (rowT s m 0)
    exact xyT s p k false
  · apply mulT (rowT s m 1)
    exact xyT s p k true

theorem separateT (s : Access w a) (m : SlotTime w b) (p : Ix w g) (q : Ix w h)
    {ls rs : (x : A) → List (Fin (v x))} (left : Indices w ls) (right : Indices w rs) :
    ClauseTime w (coord f v) fun x => separate (b x) (g x) (h x) (ls x) (rs x) := by
  unfold separate
  apply andT
  · apply allT left
    intro B u t i e k
    have r := s.via t e
    have z : SlotTime u (fun x => b (t x)) := Fast.via m t e
    exact ltT (projectT r z (extend p t e) (i:=i) k) (rowT r z 2)
  · apply allT right
    intro B u t i e k
    have r := s.via t e
    have z : SlotTime u (fun x => b (t x)) := Fast.via m t e
    exact ltT (rowT r z 2) (projectT r z (extend q t e) (i:=i) k)

theorem pairT (s : Access w a) (p : Ix w g) (q : Ix w h) :
    ClauseTime w (coord f v) fun x => slot (a x).row (.inl (g x,h x)) := by
  simp only [slot]
  apply separateT s _ p q (s.atRow p) (s.atRow q)
  exact q.add (s.faces.mul p)

theorem vertexT (s : Access w a) (p : Ix w g) (k : Ix w i) :
    ClauseTime w (coord f v) fun x => slot (a x).row (.inr (.inl (g x,i x))) := by
  simp only [slot]
  apply separateT s _ p p (othersT s p k)
  · exact k.pair (Fast.const [])
  · exact (s.faces.mul s.faces).add (k.add (s.verts.mul p))

theorem wedgeT (s : Access w a) (p : Ix w g) (q : Ix w h) (k : Ix w i) :
    ClauseTime w (coord f v) fun x => slot (a x).row (.inr (.inr (g x,h x,i x))) := by
  simp only [slot]
  apply separateT s _ p q (othersT s p k) (s.atRow q)
  exact (s.faces.mul s.faces).add ((s.faces.mul s.verts).add
    ((k.add (s.verts.mul q)).add ((s.faces.mul s.verts).mul p)))

end
end VertexMachine.Universal


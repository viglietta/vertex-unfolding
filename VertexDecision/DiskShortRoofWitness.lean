import VertexDecision.DiskShortRoofArrows

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}


open FrameRecover Variants

variable {F V : Type} {p : V → V3} {u : F → V → Prop} {a : V → V → Prop}

def witness (D : Direction u a) (z : F → V → V2) (f : F) :=
  ∃ x y w : V, a x y ∧ u f x ∧ u f y ∧ u f w ∧ w ≠ x ∧ w ≠ y ∧
    (D.forward f x y ↔ 0 < Cell.turn (z f x) (z f y) (z f w))

theorem records {D : Direction u a} {z : F → V → V2} {f : F} {t : FaceTriple} {L : V3 → V2}
    (mark : D.Matches p f t) (eq : z f = L ∘ p) (up : t.positive L) : witness D z f := by
  obtain ⟨x,y,w,e,r,s,b,l,k,h,A,C,P⟩ := mark
  refine ⟨x,y,w,e,r,s,b,l,k,fun _ => ?_,fun _ => h⟩
  have a := FaceTriple.determinant.mp up
  rw [A,C,P] at a
  rw [eq]
  exact a

theorem given_frame [Fintype V] [Fintype F] {s : F → V3 → Prop}
    (h : PolyhedralSphere s p u a) (D : Direction u a) : ∃ frame, Faithful D frame := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) h.size)
  obtain ⟨f,_⟩ := h.surface v
  let fs : FrameRecover.Index F := ⟨Finset.univ.toList,f,by simp⟩
  let vs : FrameRecover.Index V := ⟨Finset.univ.toList,v,by simp⟩
  let r := fun i x y => decide (D.forward i x y)
  exact ⟨_,assembled (ports_correct vs u a r D (fun _ _ _ _ _ _ => decide_eq_true_iff) h.twoSides) fs h vs⟩

theorem upward [Fintype V] [Fintype F] {D : Direction u a} {z : F → V → V2} {frame : Variants.Frame F V}
    (h : PolyhedralSphere (FaceOn p u) p u a) (faith : Faithful D frame) (iso : StrictTree.Metric p u z)
    (test : ∀ f, witness D z f) : Variants.Up frame z := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) h.size)
  let _ : Nonempty V := ⟨v⟩
  let G := fun i => z i ∘ Function.invFun p
  have eq (f : F) (x : V) : G f (p x) = z f x := by
    simp [G,Function.leftInverse_invFun h.distinct x]
  have rigid (f : F) : Direction.Rigid (FaceOn p u f) (G f) := by
    rintro _ _ ⟨x,m,rfl⟩ ⟨y,n,rfl⟩
    rw [eq,eq]
    exact iso f x y m n
  have same : z = fun f => G f ∘ p := funext fun f => funext fun x => (eq f x).symm
  rw [same]
  apply (Faithful.positive h faith rigid).mpr
  intro f
  obtain ⟨x,y,w,e,r,s,b,l,k,iff⟩ := test f
  apply Direction.agrees h D (rigid f) e r s b l k
  rw [eq,eq,eq]
  exact iff

end VertexDecision.DiskSection.ShortBand.Profile.Roof

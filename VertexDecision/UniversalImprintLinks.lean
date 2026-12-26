import VertexDecision.UniversalImprintRows

noncomputable section
namespace VertexDecision.Universal.Imprint
open Flare Tilt Branches Ten Ten.World UniversalWrite
open Decor (Seating Rims Weld Sound main)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {d : ℕ}
    {r : Rims flip} {a : Sound D} {L : ℚ} {α : ℕ → Turn}

open Cap Filter _root_.Topology
variable {g : F → V2 → V2} {s : Seating r a L} {σ : F → Stage}

def patch (s : Seating r a L) (d : ℕ) (α : ℕ → Turn) (g : F → V2 → V2) :
    Decor.Face D d → Set V2
  | .inl i => core r g i
  | .inr (w,j,i) => extras s d α g w j i.val

theorem step_at (s : Seating r a L) (d : ℕ) (α : ℕ → Turn) (g : F → V2 → V2)
    (v : Fringe s d α g) (w : Weld D) (j : Bool) (i : Fin (d+3)) :
    patch s d α g (Decor.copy flip w (Stock.node d j (i.val+1))) =
      extras s d α g w j (i.val+1) := by
  rw [Stock.node]
  split
  · rfl
  next t =>
    rw [show i.val+1 = d+3 by omega,v.fixed]
    rfl

theorem connected (m : Base r g σ) (h : Opening.Decorated d L α) (v : Fringe s d α g)
    (c : Exclusive.Clear D.pins) (e : Decor.Edge D d) :
    convexHull ℝ (patch s d α g ((Decor.graph d flip).left e)) ∩
      convexHull ℝ (patch s d α g ((Decor.graph d flip).right e)) =
    {layout s d α g ((Decor.graph d flip).left e)
      (Decor.joint L (r.base c).point (.inl e))} := by
  rcases e with k|⟨w,j,i⟩
  · exact m.joined _ (List.get_mem _ k)
  change convexHull ℝ (extras s d α g w j i.val) ∩
    convexHull ℝ (patch s d α g (Decor.copy flip w (Stock.node d j (i.val+1)))) =
    {g _ (localMap _ _ (Opening.layout d L α false j i.val
      (real2 (Stock.attachment L j d i.val))))}
  rw [step_at _ _ _ _ v,Stock.pinned,Opening.layout_pin false (by omega)]
  exact row_pin m.rigid h (by omega)

theorem staged (m : Base r g σ) (s : Seating r a L) (d : ℕ) (α : ℕ → Turn)
    (c : Exclusive.Clear D.pins) (e : Decor.Edge D d) :
    Stage.Joint (carry flip σ d ((Decor.graph d flip).left e))
      (carry flip σ d ((Decor.graph d flip).right e))
      (layout s d α g ((Decor.graph d flip).left e) (Decor.joint L (r.base c).point (.inl e))) := by
  rcases e with k|⟨w,j,i⟩
  · have t := List.get_mem D.pins k
    have a := m.joint _ t
    rw [baseAt,← m.pin _ t] at a
    exact a.reverse
  change Stage.Joint (σ (main flip w false))
    (carry flip σ d (Decor.copy flip w (Stock.node d j (i.val+1)))) _
  rw [Stock.node]
  split <;> exact .same _ _

end VertexDecision.Universal.Imprint

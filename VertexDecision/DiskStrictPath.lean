import VertexDecision.DiskStrictWalk

noncomputable section
namespace VertexDecision.DiskStrict
open Flare DiskSection

theorem Panel.oriented {A B P Q : V3} {t : ℝ} {g : V3 → V2}
    (ok : Panel P Q A B t g) (tp : 0 < t)
    {X : V3} (atX : X=P ∨ X=Q) : 0 < Cell.turn (g A) (g B) (g X) := by
  have above : (g A).2 < (g X).2 := by linarith only [(ok.inside X atX).2.2,tp]
  simp only [Cell.turn,Plane.det,Prod.fst_sub,Prod.snd_sub,← ok.horizontal,sub_self,
    zero_mul,sub_zero]
  exact mul_pos (sub_pos.mpr ok.forward) (sub_pos.mpr above)

variable {D : Type} {b : Batch D} {M : ℝ} {d : D} {o : Index} {z : V2}

theorem Walk.steps (s : Walk b M d o z) {i j : Fin 14} (h : i.val+1 = j.val) :
    next (next (start o i.val)) = start o j.val ∧
    (s.part i).full ∩ (s.part j).full = {(s.part i).c} ∧
    (s.part i).T ∩ (s.part j).S = {(s.part i).c} ∧
    Disjoint (s.part i).before (s.part j).full ∧ Disjoint (s.part i).full (s.part j).after :=
  ⟨by rw [← h,advance],Piece.follows (s.link i j h)⟩

theorem Walk.cover (s : Walk b M d o z) (k : Index) :
    ∃! i : Fin 14 × Bool, label o i = k ∧
      (s.part i.1).Realizes b M d (start o i.1.val) := by
  obtain ⟨i,e⟩ := (labels o).2 k
  exact ⟨i,⟨e,s.fits _⟩,fun _ a => (labels o).1 (a.1.trans e.symm)⟩

end VertexDecision.DiskStrict

namespace VertexDecision.DiskSection.Batch.Valid
open Flare DiskStrict

variable {F D : Type} {M q B : ℝ} {walls : F → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ} {b : Batch D}

theorem strict_walk (valid : b.Valid M q walls rim rank) (frame : Frames walls rim)
    (bp : 0 < B) (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    (d : D) (far : 2*M*B ≤ b.t d)
    (tip : ∃ j : Fin 29, b.W d = (b.chart d).candidate q (1000*M*b.t d) j)
    (o : Index) (z : V2) : Nonempty (Walk b M d o z) := by
  apply chain
  intro i a
  obtain ⟨g,r,start⟩ := valid.horizontal frame bp small d far i false a
  let p := g (b.high d i)
  obtain ⟨h,u,v,large,_,caps⟩ := valid.strict_pair frame bp small d far tip i p
  let w := diagonal p h
  let q := diagonal p (2*h)
  obtain ⟨f,s,finish⟩ := valid.horizontal frame bp small d far (next i) false q
  change f (b.low d (next i)) = q at finish
  have m := s.span
  rw [finish] at m
  have hp : 0 < h := lt_trans
    (mul_pos (mul_pos (by norm_num) (by linarith only [valid.space.big])) (valid.positive d)) large
  have lower : w.2 < p.2 := sub_lt_self _ hp
  have len := r.rigid (b.high d i) (b.low d i) (.inr (.inr (.inr rfl))) (.inr (.inr (.inl rfl)))
  have step := caps.block r.span m (r.above (valid.positive d)) lower len r.horizontal
  let tile : Piece := ⟨_,p,w,q,_,u,v,_,_,step⟩
  exact ⟨tile,⟨⟨g,r,rfl,rfl,rfl⟩,⟨f,s,finish,rfl,rfl⟩,⟨h,large,rfl,rfl⟩,caps⟩,start⟩

end VertexDecision.DiskSection.Batch.Valid

namespace VertexDecision.Cap.Pins.StripCore
open Flare DiskSection Outline DiskStrict
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {c : A.StripCore} {b : Batch (UnitDisk A.WallIndex c.sel)} {B : ℝ}

private theorem diameter {U E D : Type} {u : Fintype U} {e : Fintype E}
    {M δ : ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {s : E}
    (a : @Shell.Clear U E D u e M δ walls rim s) :
    0 < δ ∧ (∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ δ^2) :=
  ⟨a.positive,a.small⟩

private theorem height_bound {m l x y : ℝ} (high : 10000 ≤ m)
    (pos : 0 < l) (le : l ≤ x) (low : 4*m*x ≤ y) : 2*m*l ≤ y := by
  have mp : 0 < m := by linarith only [high]
  linarith only [low,mul_le_mul_of_nonneg_left le mp.le,mul_pos mp pos]

theorem Scheduled.strict_walk (s : c.Scheduled B b) (large : 4*c.L ≤ B)
    (d : UnitDisk A.WallIndex c.sel) (o : Index) (z : V2) :
    Nonempty (DiskStrict.Walk b c.M d o z) := by
  have info := diameter c.ready.clear
  have far := height_bound c.ready.space.big info.1 large (s.scale d)
  exact s.1.1.strict_walk c.ready.core.frame info.1 info.2 d far (s.1.2.2 d) o z

end
end VertexDecision.Cap.Pins.StripCore

import VertexDecision.DiskShortArms

noncomputable section
namespace VertexDecision.Shell
open Flare Cap DiskSection

variable {U E D K : Type}
variable [Fintype U] [Fintype E] [Fintype D]
variable {M q δ : ℝ} {walls : Core U E → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ} {b : Batch D} {g : D → Fin 3} {W : D → V3}
    {G : Links D E} {J : Links U K} {s : E} {root : U} {v : K → V3}

def Clear.short_shield (r : Rims (ShortBand.faces b g W walls) G s root)
    (h : ShortBand.Global M q walls rim rank b g W) (frame : Frames walls rim)
    (c : Clear M δ walls rim s) (far : ∀ d, 2*M*range U E δ ≤ b.t d) : Shield (parts r) where
  diameter := δ
  angle := DiskArms.theta M
  pos := c.positive
  theta := (DiskArms.theta_range h.valid.space.big).1
  small := (DiskArms.theta_range h.valid.space.big).2
  core := c.small
  distinct := by
    intro d e p u x a z
    obtain ⟨i,_,hi⟩ := (ShortBand.Global.at_panel (b:=b) (g:=g) (W:=W) (walls:=walls) d p x).mp a
    obtain ⟨j,_,hj⟩ := (ShortBand.Global.at_panel (b:=b) (g:=g) (W:=W) (walls:=walls) e u x).mp z
    exact h.equal_disk (hi.trans hj.symm)
  ends := by
    have one : 1 ≤ Fintype.card (Core U E) := by
      let _ : Nonempty (Core U E) := ⟨firstWall⟩
      exact Fintype.card_pos
    have scale : δ ≤ range U E δ := by
      unfold range
      have u : (1:ℝ) ≤ Fintype.card (Core U E) := by exact_mod_cast one
      linarith only [mul_le_mul_of_nonneg_right u c.positive.le,c.positive]
    intro f d a p u v
    exact h.arms_at frame (c.positive.trans_le scale)
      (fun f x y u v => (c.small f x y u v).trans (pow_le_pow_left₀ c.positive.le scale 2))
      (far d) u v
  narrow := by
    intro a ha k hk z u v
    obtain ⟨e,ne,rfl⟩ := mem.mp ha
    obtain ⟨x,rfl⟩ := (classification r).mp hk
    obtain ⟨w,wp,width,test⟩ := c.margin e ne x z u v
    refine ⟨w,wp,width,?_⟩
    intro d d' dd p q i j ai pi aj qj
    obtain ⟨k,_,rfl⟩ := h.contact ai pi
    obtain ⟨l,_,rfl⟩ := h.contact aj qj
    exact test d d' dd _ _ ai aj

theorem Clear.short_extract (r : Rims (ShortBand.faces b g W walls) G s root)
    (h : ShortBand.Global M q walls rim rank b g W) (frame : Frames walls rim)
    (c : Clear M δ walls rim s) (far : ∀ d, 2*M*range U E δ ≤ b.t d)
    (j : Contacts (ShortBand.faces b g W walls) J v) (dev : Development (ShortBand.faces b g W walls)) (conn : dev.connected) :
    (cut dev).connected ∧ keeps (face := ShortBand.faces b g W walls) (cut dev) J v :=
  take_out r (c.short_shield r h frame far) (ShortBand.cap 0) j dev conn

end VertexDecision.Shell

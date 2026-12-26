import VertexDecision.DiskBatch
import VertexDecision.Shell

noncomputable section
namespace VertexDecision.DiskSection

open Flare DiskMap DiskArms

theorem nearby {t B : ℝ} {a p : V3} (pos : 0 < B) (far : 8*B ≤ t)
    (small : sq3 (a-p) ≤ B^2) : Nearby t a p := by
  have sq (x : ℝ) (u : x^2 ≤ B^2) : |x| ≤ t/8 := by
    have := (sq_le_sq₀ (abs_nonneg x) pos.le).mp (by rwa [sq_abs])
    linarith only [this,far]
  simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub] at small
  constructor
  · exact sq _ (by nlinarith only [small,sq_nonneg (a.2.1-p.2.1),sq_nonneg (a.2.2-p.2.2)])
  · exact sq _ (by nlinarith only [small,sq_nonneg (a.1-p.1),sq_nonneg (a.2.2-p.2.2)])
  · exact sq _ (by nlinarith only [small,sq_nonneg (a.1-p.1),sq_nonneg (a.2.1-p.2.1)])

variable {F D : Type} {M q B : ℝ} {walls : F → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ} {b : Batch D}

namespace Batch.Valid

variable (h : b.Valid M q walls rim rank)

include h

theorem contact {f : F} {d : D} {a : Panel} {p : V3}
    (w : walls f p) (onF : b.panel d a p) :
    ∃ i, has a (base i) ∧ rim d (b.sort d i) = p := by
  obtain ⟨x,hit,rfl⟩ := (h.at_panel d a p).mp onF
  obtain ⟨i,rfl⟩ := h.core_only f d x w
  exact ⟨i,hit,(h.at_base d i).symm⟩

theorem broad (frame : Frames walls rim) (bp : 0 < B)
    (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    {d : D} (far : 2*M*B ≤ b.t d) (i : Index) (j : Fin 3) :
    Nearby (b.t d) ((b.chart d).foot i) (rim d j) := by
  have ht : 8*B ≤ b.t d := by
    linarith only [mul_le_mul_of_nonneg_right h.space.big bp.le,far,bp]
  apply nearby bp ht
  rw [Chart.foot_eq,(h.ready d).exact,Function.comp_apply]
  by_cases e : b.sort d (node i).origin = j
  · rw [e,sub_self]
    simp [sq3,dot3,sq_nonneg]
  · obtain ⟨f,a,_⟩ := frame.neighbors d _ _ e
    exact small f _ _ a.1 a.2

theorem full_panel (frame : Frames walls rim) (bp : 0 < B)
    (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    {d : D} (far : 2*M*B ≤ b.t d) (i : Index) (j : Fin 3) :
    ∃ x y, Branches.FlatPanel (rim d j) ((b.chart d).point (b.t d) i)
      ((b.chart d).point (b.t d) (next i)) (DiskArms.scale (b.t d)) (tilt M) x y := by
  rw [← (h.ready d).scale]
  exact (h.ready d).valid.flat (h.positive d) i _ (h.broad frame bp small far _ _)
    (h.broad frame bp small far _ _)

theorem arms_at (frame : Frames walls rim) (bp : 0 < B)
    (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    {d : D} (far : 2*M*B ≤ b.t d) {f : F} {a : Panel} {p : V3}
    (w : walls f p) (onF : b.panel d a p) :
    ∃ u v L, b.panel d a u ∧ b.panel d a v ∧
      0 < L ∧ 200*B ≤ theta M*L ∧ Arms (theta M) L (u-p) (v-p) := by
  obtain ⟨j,k,rfl⟩ := h.contact w onF
  rcases a with ⟨z,i⟩
  have e : z = false := k.1
  subst z
  let P := (b.chart d).point (b.t d)
  have l : b.panel d (false,i) (P i) := .inr (.inr (.inl rfl))
  have r : b.panel d (false,i) (P (next i)) := .inr (.inr (.inr rfl))
  rw [← (h.ready d).scale] at far ⊢
  rcases (h.ready d).valid.near i _ (h.broad frame bp small (by rwa [(h.ready d).scale] at far) _ (b.sort d j))
      (h.broad frame bp small (by rwa [(h.ready d).scale] at far) _ _) with ⟨a,c⟩|⟨a,c⟩
  · exact ⟨_,_,_,l,r,end_test a c (b.chart d).big bp far⟩
  · exact ⟨_,_,_,r,l,end_test a c (b.chart d).big bp far⟩

end Batch.Valid
end VertexDecision.DiskSection

namespace VertexDecision.Shell
open Flare Cap DiskSection DiskMap

variable {U E D K : Type}
variable [Fintype U] [Fintype E] [Fintype D]

def range (U E : Type) [Fintype U] [Fintype E] (δ : ℝ) :=
  2*(Fintype.card (Core U E) : ℝ)*δ

structure Clear (M δ : ℝ) (walls : Core U E → V3 → Prop) (rim : D → Fin 3 → V3) (s : E) : Prop where
  positive : 0 < δ
  small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ δ^2
  margin : ∀ e, e ≠ s → ∀ u z, walls (filler e) z → walls (.inl u) z →
    ∃ w : ℝ, 0 ≤ w ∧ Width3 (walls (.inl u)) (w+3*DiskArms.theta M*range U E δ) ∧
      ∀ d d', d ≠ d' → ∀ i j, walls (filler e) (rim d i) → walls (filler e) (rim d' j) →
        sq3 (rim d i-rim d' j) ≤ w^2

variable {M q δ : ℝ} {walls : Core U E → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ} {b : Batch D}
    {G : Links D E} {J : Links U K} {s : E} {root : U} {v : K → V3}

def Clear.shield (r : Rims (b.faces walls) G s root)
    (h : b.Valid M q walls rim rank) (frame : Frames walls rim)
    (c : Clear M δ walls rim s) (far : ∀ d, 2*M*range U E δ ≤ b.t d) : Shield (parts r) where
  diameter := δ
  angle := DiskArms.theta M
  pos := c.positive
  theta := (DiskArms.theta_range h.space.big).1
  small := (DiskArms.theta_range h.space.big).2
  core := c.small
  distinct := by
    intro d e p u x a z
    obtain ⟨i,_,hi⟩ := (h.at_panel d p x).mp a
    obtain ⟨j,_,hj⟩ := (h.at_panel e u x).mp z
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

theorem Clear.extract (r : Rims (b.faces walls) G s root)
    (h : b.Valid M q walls rim rank) (frame : Frames walls rim)
    (c : Clear M δ walls rim s) (far : ∀ d, 2*M*range U E δ ≤ b.t d)
    (j : Contacts (b.faces walls) J v) (dev : Development (b.faces walls)) (conn : dev.connected) :
    (cut dev).connected ∧ keeps (face := b.faces walls) (cut dev) J v :=
  take_out r (c.shield r h frame far) (cap 0) j dev conn

end VertexDecision.Shell

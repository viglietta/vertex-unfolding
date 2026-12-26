import Flare.Truncate
import Flare.Pattern
import Flare.Local

noncomputable section
namespace Flare.Stack
open Sections

private theorem arrange (x : Fin 3 → ℝ) (h : Function.Injective x) :
    ∃ o : Fin 3 ≃ Fin 3, x (o 0) < x (o 1) ∧ x (o 1) < x (o 2) := by
  have h1 := lt_or_gt_of_ne (h.ne (show (0:Fin 3) ≠ 1 by decide))
  have h2 := lt_or_gt_of_ne (h.ne (show (1:Fin 3) ≠ 2 by decide))
  have h3 := lt_or_gt_of_ne (h.ne (show (0:Fin 3) ≠ 2 by decide))
  have order : ∃ a b c : Fin 3, x a < x b ∧ x b < x c := by
    rcases h1 with a|a <;> rcases h2 with b|b <;> rcases h3 with c|c <;>
      first | exact ⟨0,1,2,a,b⟩ | exact ⟨0,2,1,c,b⟩ | exact ⟨1,0,2,a,c⟩ |
        exact ⟨1,2,0,b,c⟩ | exact ⟨2,0,1,c,a⟩ | exact ⟨2,1,0,b,a⟩
  obtain ⟨a,b,c,u,v⟩ := order
  have ha := ne_of_apply_ne x u.ne
  have hb := ne_of_apply_ne x v.ne
  have hc := ne_of_apply_ne x (u.trans v).ne
  let f : Fin 3 → Fin 3 := fun i => if i = 0 then a else if i = 1 then b else c
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,ha,hb,hc,ha.symm,hb.symm,hc.symm]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),u,v⟩

structure Rims (n : ℕ) where
  c : Cut n
  t : ℝ
  rat : ScalarQ t
  o : Order n
  lt : ∀ v, (shear t (c.site v (o v 0))).2.2 < (shear t (c.site v (o v 1))).2.2 ∧
    (shear t (c.site v (o v 1))).2.2 < (shear t (c.site v (o v 2))).2.2

theorem rims_exist (n : ℕ) : Nonempty (Rims n) := by
  obtain ⟨c⟩ := cut_exists n
  obtain ⟨t,hq,h⟩ := c.general_position
  choose o ho using fun v => arrange _ (h v)
  exact ⟨c,t,hq,o,ho⟩

namespace Rims
variable {n : ℕ} (b : Rims n)

def pt (v : Vertex n) (i : Fin 3) := shear b.t (b.c.site v (b.o v i))
def p (v : Vertex n) := b.pt v 0
def r (v : Vertex n) := b.pt v 1
def s (v : Vertex n) := b.pt v 2
def wall (f : Facet n) := dual b.t (normal f)
def height := 1 - b.c.gap
def core (f : Facet n) (x : V3) := ∃ v k, holds b.o f v k ∧ b.pt v (index k) = x

theorem level (v : Vertex n) (i : Fin 3) : dot3 (axis v) (b.pt v i) = b.height := by
  rw [pt, shear_axis, b.c.clip]; rfl
theorem off {v w : Vertex n} (h : w ≠ v) (i : Fin 3) :
    dot3 (axis w) (b.pt v i) < b.height := by
  rw [pt,shear_axis]
  exact b.c.below h _

theorem supports (f : Facet n) (v : Vertex n) (i : Fin 3) :
    dot3 (b.wall f) (b.pt v i) ≤ offset f ∧
    (dot3 (b.wall f) (b.pt v i) = offset f ↔ holds b.o f v (tip i)) := by
  simp only [wall, pt, shear_eval, holds, rim_tip, true_and, index_tip]
  exact b.c.support_site _ _ _

theorem omits (v : Vertex n) (i j : Fin 3) :
    dot3 (b.wall (facet v (b.o v j))) (b.pt v i) = offset (facet v (b.o v j)) ↔ j ≠ i := by
  simp only [wall,pt,shear_eval,b.c.on_neighbor,ne_eq,Equiv.apply_eq_iff_eq]

theorem up (v : Vertex n) :
    0 < (b.r v - b.p v).2.2 ∧ 0 < (b.s v - b.r v).2.2 :=
  ⟨sub_pos.mpr (b.lt v).1, sub_pos.mpr (b.lt v).2⟩

def sector (v w : Vertex n) : V3 := if v = w then axis v else axis v - axis w

theorem sector_flat (v w : Vertex n) : (sector v w).2.2 = 0 := by
  unfold sector
  split <;> simp [axis_flat]

theorem sector_pos (v w : Vertex n) (i : Fin 3) : 0 < dot3 (sector v w) (b.pt v i) := by
  unfold sector
  split
  · rw [b.level]
    exact sub_pos.mpr b.c.small
  · have h := b.off (v := v) (w := w) (Ne.symm (by assumption)) i
    have e := b.level v i
    simp only [dot3, Prod.fst_sub, Prod.snd_sub] at *
    linarith

theorem independent (v : Vertex n) :
    Stretch.crossNonzero (b.r v - b.p v) (b.s v - b.r v) := by
  apply horizontal_minor (b.up v).1
  intro a c e
  have h (j : Fin 3) :
      a * (dot3 (b.wall (facet v (b.o v j))) (b.pt v 1) -
        dot3 (b.wall (facet v (b.o v j))) (b.pt v 0)) +
      c * (dot3 (b.wall (facet v (b.o v j))) (b.pt v 2) -
        dot3 (b.wall (facet v (b.o v j))) (b.pt v 1)) = 0 := by
    have he := congrArg (dot3 (b.wall (facet v (b.o v j)))) e
    rw [dot_add_right,dot_scale_right,dot_scale_right,dot_sub_right,dot_sub_right] at he
    exact he.trans (by simp [dot3])
  constructor
  · have e0 := h 0
    rw [(b.omits v 1 0).mpr (by decide), (b.omits v 2 0).mpr (by decide),
      sub_self,mul_zero,add_zero] at e0
    exact (mul_eq_zero.mp e0).resolve_right (sub_ne_zero.mpr
      (Ne.symm fun eq => (b.omits v 0 0).mp eq rfl))
  · have e2 := h 2
    rw [(b.omits v 1 2).mpr (by decide), (b.omits v 0 2).mpr (by decide),
      sub_self,mul_zero,zero_add] at e2
    exact (mul_eq_zero.mp e2).resolve_right (sub_ne_zero.mpr
      fun eq => (b.omits v 2 2).mp eq rfl)

def suitable (v : Vertex n) (a : Rays) : Prop :=
  (∀ x, ¬ rim x →
    0 < dot3 (axis v) (a.dir (b.r v - b.p v) (b.s v - b.r v) x) ∧
    (∀ w, 0 < dot3 (sector v w) (a.dir (b.r v - b.p v) (b.s v - b.r v) x)) ∧
    ∀ f, dot3 (b.wall f) (a.dir (b.r v - b.p v) (b.s v - b.r v) x) ≠ 0) ∧
  (∀ g, (a.dir (b.r v - b.p v) (b.s v - b.r v) (pair g).1).2.2 *
    (a.dir (b.r v - b.p v) (b.s v - b.r v) (pair g).2).2.2 < 0)

theorem ptQ (v : Vertex n) (i : Fin 3) : PointQ (b.pt v i) :=
  shearQ b.rat (b.c.siteQ v _)

theorem rays (v : Vertex n) : ∃ a : Rays, a.rational ∧ b.suitable v a := by
  have h : 0 < dot3 (axis v) (b.p v) := by
    rw [p,b.level]
    exact sub_pos.mpr b.c.small
  exact rays_exist_rat _ _ _ _ (sector v) b.wall (b.up v).1 (b.up v).2 (axis_flat v) h
    (sector_flat v) (fun w => b.sector_pos v w 0) vertical
    ((b.ptQ v 1).sub (b.ptQ v 0)) ((b.ptQ v 2).sub (b.ptQ v 1)) (b.ptQ v 0)

end Rims
end Flare.Stack

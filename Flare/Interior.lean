import Flare.Packing
import Flare.Stretch
import Mathlib.Analysis.Convex.Hull

namespace Flare

open Filter Topology Plane

theorem OpenTriangle.mem_convex {A : Set V2} (conv : Convex ℝ A) {p u v x : V2}
    (hp : p ∈ A) (hu : u ∈ A) (hv : v ∈ A) (h : OpenTriangle p u v x) : x ∈ A := by
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := h
  have total := add_pos ha hb
  have ratio : b / (a + b) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos hb total).le, (div_le_one total).mpr (le_add_of_nonneg_left ha.le)⟩
  have base := conv.add_smul_sub_mem hu hv ratio
  have e : p + a • (u - p) + b • (v - p) =
      p + (a+b) • (u + (b / (a+b)) • (v-u) - p) := by
    rw [smul_sub (a+b), smul_add, smul_smul, mul_div_cancel₀ _ total.ne']
    apply Prod.ext <;> simp <;> ring
  rw [e]
  exact conv.add_smul_sub_mem hp base ⟨total.le, hs.le⟩

theorem OpenTriangle.mem_interior {A : Set V2} (conv : Convex ℝ A) {p u v x : V2}
    (hp : p ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hd : det (u - p) (v - p) ≠ 0) (h : OpenTriangle p u v x) :
    x ∈ interior A := by
  obtain ⟨a,b,ha,hb,hs,hx⟩ := h
  let U := u - p
  let V := v - p
  let r (y : V2) := det (y-x) V / det U V
  let s (y : V2) := det U (y-x) / det U V
  have hr : Continuous (fun y => a + r y) := by unfold r det; fun_prop
  have ht : Continuous (fun y => b + s y) := by unfold s det; fun_prop
  have pa : ∀ᶠ y in 𝓝 x, 0 < a + r y :=
    continuous_const.continuousAt.eventually_lt hr.continuousAt (by simpa [r,det] using ha)
  have pb : ∀ᶠ y in 𝓝 x, 0 < b + s y :=
    continuous_const.continuousAt.eventually_lt ht.continuousAt (by simpa [s,det] using hb)
  have sum : ∀ᶠ y in 𝓝 x, a + r y + (b + s y) < 1 :=
    (hr.add ht).continuousAt.eventually_lt continuous_const.continuousAt
      (by simpa [r,s,det] using hs)
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset ((pa.and pb).and sum) ?_
  rintro y ⟨⟨ay,by'⟩,sy⟩
  have expansion : y - x = r y • U + s y • V := by
    change det U V ≠ 0 at hd
    unfold r s
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul] <;> field_simp <;> unfold det <;> ring
  refine OpenTriangle.mem_convex conv hp hu hv ⟨_,_,ay,by',sy,?_⟩
  calc
    y = x + (y - x) := (add_sub_cancel ..).symm
    _ = p + a • U + b • V + (r y • U + s y • V) := congrArg₂ (· + ·) hx expansion
    _ = _ := by simp only [add_smul,U,V]; ac_rfl

theorem inside_interior {s : V3 → Prop} {g : V3 → V2} {x : V2} (h : Inside s g x) :
    x ∈ interior (convexHull ℝ (g '' {v | s v})) := by
  obtain ⟨p,u,v,hp,hu,hv,indep,tri⟩ := h
  have hd : det (g u - g p) (g v - g p) ≠ 0 := by
    intro e
    have he := gram (g u - g p) (g v - g p)
    rw [e] at he
    linarith
  have sub (q : V3) (hq : s q) : g q ∈ convexHull ℝ (g '' {z | s z}) :=
    subset_convexHull _ _ ⟨q,hq,rfl⟩
  exact tri.mem_interior (convex_convexHull _ _) (sub p hp) (sub u hu) (sub v hv) hd

end Flare

import VertexDecision.LinkAxis

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open scoped Classical

variable {s k : ℝ} {l : Bool}

def angle : ℝ := 16/10^13
def slantBar (k : ℝ) := Tilt.spin (-angle) (k,100)
def stretch (s : ℝ) (l : Bool) := if l then s^4 else 0
def plankAxis (s : ℝ) (l : Bool) := slantBar (stretch s l)

theorem plank_dist (s : ℝ) (l : Bool) :
    sq2 (plankAxis s l) = (Descriptor.plank l).factor s := by
  unfold plankAxis slantBar
  rw [Tilt.spin_norm]
  simp only [sq2,dot2,Descriptor.factor,stretch]
  ring

theorem stretch_limit (h : Tiny s) (l : Bool) :
    0 ≤ stretch s l ∧ stretch s l ≤ 1/10^30 := by
  unfold stretch
  split
  · exact ⟨by positivity,(pow_le_pow_left₀ h.1.le h.2 4).trans (by norm_num)⟩
  · norm_num

theorem slant_bounds (a : 0 ≤ k) (b : k ≤ 1/10^30) :
    99 < (slantBar k).2 ∧ (slantBar k).2 < 101 ∧
    31*thin/10 ≤ (slantBar k).1/(slantBar k).2 ∧
      (slantBar k).1/(slantBar k).2 ≤ 33*thin/10 := by
  have r : 99 < (slantBar k).2 := by
    norm_num [slantBar,angle,Tilt.spin,Tilt.cosine,Tilt.scale]
    linarith
  refine ⟨r,?_,?_⟩
  · norm_num [slantBar,angle,Tilt.spin,Tilt.cosine,Tilt.scale]
    linarith
  have u : 0 < (slantBar k).2 := by linarith
  rw [le_div_iff₀ u,div_le_iff₀ u]
  norm_num [slantBar,angle,Tilt.spin,Tilt.cosine,Tilt.scale,thin]
  constructor <;> linarith

theorem level_eq {u : V2} (pos : 0 < u.2) (x : V2) :
    dot2 u x = u.2 * level (u.1/u.2) x := by
  unfold dot2 level
  field_simp
  ring

theorem level_extremes {e t : ℝ} (a : 31*thin/10 ≤ e) (b : e ≤ 33*thin/10)
    (p : 0 < t) (h : t ≤ 1/10^16) (x : V2) (m : x ∈ outline (bar t)) :
    (x ≠ 0 → level e 0 < level e x) ∧ (x ≠ E → level e x < level e E) := by
  have ep : 0 < e := by unfold thin at a; linarith
  have f := mul_pos ep p
  have g := mul_le_mul_of_nonneg_left h ep.le
  simp only [outline,Lock.Plate.corners,Set.mem_ofPred_eq,bar,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [level,next,lower,upper,E,perp,Prod.fst_zero,Prod.snd_zero,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals simp only [thin] at a b ⊢
  all_goals constructor <;> intro ne <;> first | contradiction | linarith

theorem ends_plank (h : Tiny s) (l : Bool) :
    Leads (plankAxis s l) 0 ((Descriptor.plank l).cornerSet s) ∧
    Leads (-(plankAxis s l)) E ((Descriptor.plank l).cornerSet s) := by
  obtain ⟨a,b⟩ := stretch_limit h l
  obtain ⟨m,_,p,q⟩ := slant_bounds a b
  have u : 0 < (plankAxis s l).2 := lt_trans (by norm_num) m
  constructor
  · intro x hx ne
    rw [level_eq u,level_eq u]
    exact mul_lt_mul_of_pos_left ((level_extremes p q h.tolerance.2.2.1 h.tolerance.2.2.2 x hx).1 ne) u
  · apply leads_flip
    intro x hx ne
    rw [level_eq u,level_eq u]
    exact mul_lt_mul_of_pos_left ((level_extremes p q h.tolerance.2.2.1 h.tolerance.2.2.2 x hx).2 ne) u

theorem plank_fit (h : Tiny s) (q : ScalarQ s) (l : Bool) :
    Lens.Fits ((Descriptor.plank l).outlineAt s) ((Descriptor.plank l).factor s)
      ((Descriptor.plank l).widthAt s) ((Descriptor.plank l).budget s) (plankAxis s l) := by
  obtain ⟨u,v⟩ := stretch_limit h l
  obtain ⟨a,b,c,d⟩ := slant_bounds u v
  have p : 0 < (plankAxis s l).2 := lt_trans (by norm_num) a
  have t := h.tolerance.2.2
  have g := bar_projection t.1 t.2 c d
  refine ⟨?_,plank_dist s l,?_,⟨19*thin/10,by norm_num [thin],bar_width _,?_⟩,
    show 0 < plankSize by norm_num [plankSize,thin],?_⟩
  · have k : ScalarQ (stretch s l) := by unfold stretch; split <;> scalar_closure
    have r : ScalarQ (-angle) := by unfold angle; scalar_closure
    unfold plankAxis slantBar Tilt.spin Tilt.cosine Tilt.scale
    scalar_closure
  · change 0 < 10000+(stretch s l)^2
    positivity
  · change plankSize^2 ≤ (10000+(stretch s l)^2)*(19*thin/10)^2
    unfold plankSize thin
    linarith [sq_nonneg (stretch s l)]
  · intro x hx y hy e
    have r := follow0 (Descriptor.ring h (d := .plank l) trivial) g hx hy e
    have eq (z : V2) : (Descriptor.plank l).budget s z = plankSize := by
      simp [Descriptor.budget,Descriptor.large,Descriptor.widthAt]
    rw [eq,eq,min_self,abs_sub_comm,← show dot2 (plankAxis s l) (y-x) =
      dot2 (plankAxis s l) y-dot2 (plankAxis s l) x by simp [dot2]; ring,
      level_eq p,abs_mul,abs_of_pos p]
    have t' := mul_lt_mul_of_pos_left r p
    exact t'.trans (by change (slantBar (stretch s l)).2 * (14*thin/10) < plankSize
                       unfold plankSize thin
                       linarith)

end VertexDecision.Trace.Build

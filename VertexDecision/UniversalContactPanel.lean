import VertexDecision.UniversalContactBridge
import VertexDecision.UniversalPanel

noncomputable section
namespace VertexDecision.Ten.Contact
open Flare End

variable {d δ j t s : ℝ} {S : Set V2}

open Universal Universal.Lattice

variable {u : ℤ} {v w P Q : XY} {p x y : V2}

def pairEnds (d δ j t : ℝ) (p x y : V2) (b : Bool) :=
  if b then compareAt d δ j t (p-t • y) (-x) (-y) else compareAt d δ j 0 p x y

theorem pair_keeps (a : Range d δ) (ax : Slide.Axes x y) (b : Bool)
    (fp : At u P p) (fq : At u Q (p-t • y)) (v₀ : realPt v = x+j • y) (w₀ : realPt w = y)
    (small : |t| ≤ 2*δ^2) :
    ∀ k ∈ (pairBlock u P Q v w).data.corners b,
      ∃ z, At u k z ∧ z ∈ convexHull ℝ (pairEnds d δ j t p x y b) := by
  have h := (tenth_ok u).along v
  have k := (two_ok u).along w
  have l := (arm_ok u).along w
  rw [v₀] at h
  rw [w₀] at k l
  intro r hr
  cases b
  · obtain ⟨m,n,_,q⟩ := compare_pts a j (show |(0:ℝ)| ≤ 2*δ^2 by simp; positivity) ax p
    simp only [pairBlock,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact ⟨_,fp.sub h,m⟩
    · exact ⟨_,fp.add h,n⟩
    · exact ⟨_,fp.sub k,q⟩
    exact ⟨_,fp.sub l,subset_convexHull ℝ _
      (by simpa [rear,pairEnds] using compare_rear d δ j 0 p x y)⟩
  obtain ⟨m,n,_,q⟩ := compare_pts a j small (Lock.Plate.axes_neg ax) (p-t • y)
  have e : -x + j • (-y) = -(x+j • y) := by rw [smul_neg]; abel
  rw [e,smul_neg,sub_neg_eq_add] at m
  rw [e,smul_neg,← sub_eq_add_neg] at n
  rw [smul_neg,sub_neg_eq_add] at q
  simp only [pairBlock,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨_,fq.sub h,n⟩
  · exact ⟨_,fq.add h,m⟩
  · exact ⟨_,fq.add k,q⟩
  refine ⟨_,fp.add l,subset_convexHull ℝ _ ?_⟩
  have rear' : rear (p-t • y) (-y) t = p + (23/8:ℝ) • y := by
    rw [rear,smul_neg,sub_neg_eq_add,add_smul]
    abel
  rw [← rear']
  exact compare_rear _ _ _ _ _ _ _

def transverseAxis (z : Trace.Slot) (i : Fin 8) :=
  if i.val < 4 then Trace.tangent z else Slide.N

def incline (i : Fin 8) (t : Trace.Build.Test) :=
  if i.val < 4 then if i = 1 then -t.skew else t.skew else 0

theorem panel_axes (z : Trace.Slot) (i : Fin 8) :
    Slide.Axes (transverseAxis z i) (inward z i) := by
  unfold transverseAxis inward
  split_ifs <;> cases h : z.swap <;> constructor <;>
    norm_num [Trace.tangent,Trace.transverse,h,Slide.E,Slide.N,dot2,sq2]

theorem panel_line (z : Trace.Slot) (i : Fin 8) (t : Trace.Build.Test) :
    realPt (line z i t) = transverseAxis z i + incline i t • inward z i := by
  rw [line_ok]
  unfold frontLine transverseAxis incline inward
  split_ifs <;> simp

def station (d : ℝ) (u : ℤ) (z : Trace.Slot) (i : Fin 8) (t : Trace.Build.Test) :=
  pairEnds d (rate u ^ 2) (incline i t) (t.rise (rate u ^ 4))
    (Trace.focus z i) (transverseAxis z i) (inward z i)

theorem station_keeps (hu : 0 < u) (a : Range d (rate u ^ 2)) (b : Bool)
    (z : Trace.Slot) (i : Fin 8) (t : Trace.Build.Test) :
    ∀ k ∈ (panel u z i t).data.corners b,
      ∃ w, At u k w ∧ w ∈ convexHull ℝ (station d u z i t b) := by
  have e := testAt_ok hu z i (side z i) t
  rw [side_ok] at e
  refine pair_keeps a (panel_axes z i) b (focus_ok u z i) e (panel_line z i t) (side_ok z i) ?_
  have p := sq_nonneg (rate u ^ 2)
  cases t <;> simp only [Trace.Build.Test.rise,abs_le] <;> constructor <;> linarith only [p]

end VertexDecision.Ten.Contact

import VertexDecision.Rig
import VertexDecision.Sensors

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare
open VertexDecision.Slide (Near Axes move)

variable {T W c p u v a b o t w : V2} {s h m D R : ℝ} {f g : V2 → V2}

def tangentFrame (T W : V2) := if W.1=1 then -T else T

theorem flip_tangent (basis : Axes T W) : Axes (-T) W := by
  obtain ⟨a,b,c⟩ := basis
  refine ⟨?_,b,?_⟩
  · simpa [sq2,dot2] using a
  · simp [dot2] at c ⊢; linarith

theorem oriented (basis : Axes T W) : Axes (tangentFrame T W) W := by
  unfold tangentFrame; split
  · exact flip_tangent basis
  · exact basis

def Triple (s : ℝ) (p u v c : V2) (D R : ℝ) (T W : V2) :=
  let U := tangentFrame T W
  let t := place u v U
  let w := place u v W
  let l := c-D • T
  let r := c+D • T
  0 < D ∧ (6*R+4)*s ≤ 1/20 ∧ Near R l ∧ Near R c ∧ Near R r ∧
  facing s l U W (move s p u v l) t w 0 0 ∧
  facing s c (-U) (-W) (move s p u v c) (-t) (-w) 0 0 ∧
  facing s r U W (move s p u v r) t w 0 0

theorem axes_place (axes : Axes u v) (basis : Axes T W) :
    Axes (place u v T) (place u v W) := by
  have dot (a b : V2) : dot2 (place u v a) (place u v b) = dot2 a b := by
    obtain ⟨i,j,k⟩ := axes
    simp [dot2,sq2,place] at i j k ⊢
    linear_combination a.1*b.1*i + a.2*b.2*j + (a.1*b.2+a.2*b.1)*k
  exact ⟨(dot _ _).trans basis.first,(dot _ _).trans basis.second,(dot _ _).trans basis.perp⟩

theorem Triple.read (trip : Triple s p u v c D R T W) (axes : Axes u v) (basis : Axes T W) :
    Slide.Across T W s p u v c D R := by
  obtain ⟨i,j,k,l,r,x,y,z⟩ := trip
  have aligned := axes_place axes (oriented basis)
  have flip {a b : V2} (h : Slide.Front a (tangentFrame T W) b (move s p u v a)) :
      Slide.Front a T b (move s p u v a) := by
    unfold tangentFrame at h
    split at h
    · exact swap_front h
    · exact h
  refine ⟨i,j,k,l,r,flip ?_,flip (swap_front ?_),flip ?_⟩
  · simpa using x.read (oriented basis) aligned (by norm_num)
  · simpa using y.read (axes_neg (oriented basis)) (axes_neg aligned) (by norm_num)
  · simpa using z.read (oriented basis) aligned (by norm_num)

theorem move_fixed (s : ℝ) (p z : V2) :
    move s p E N z = z + (p.1,p.2+2*s^2) := by
  apply Prod.ext <;> simp [move,E,N] <;> ring

theorem Triple.forward (pos : 0 < s) (sm : s ≤ 1/10000) (basis : Axes T W)
    (wide : 0 < D) (tiny : (6*R+4)*s ≤ 1/20)
    (left : Near R (c-D • T)) (mid : Near R c) (right : Near R (c+D • T))
    (gap : dot2 W (p.1,p.2+2*s^2) = 0) : Triple s p E N c D R T W := by
  have f (z : V2) : dot2 W (move s p E N z) = dot2 W z := by
    rw [move_fixed]
    simp [dot2] at gap ⊢
    linarith
  have std (z : V2) : place E N z = z := by apply Prod.ext <;> simp [place,E,N]
  have basis := oriented basis
  simp only [Triple,std]
  refine ⟨wide,tiny,left,mid,right,?_,?_,?_⟩
  · apply facing.create pos sm basis (by norm_num) (by norm_num)
    simp only [zero_smul,sub_zero,f,le_refl]
  · apply facing.create pos sm (axes_neg basis) (by norm_num) (by norm_num)
    have eq := f c
    simp only [zero_smul,sub_zero]
    simp [dot2] at eq ⊢
    linarith
  · apply facing.create pos sm basis (by norm_num) (by norm_num)
    simp only [zero_smul,sub_zero,f,le_refl]

theorem read_tether (r : Rig s h p u v b f g) (pos : 0 < s) (sm : s ≤ 1/10000)
    (basis : Axes T W) (tr : Triple s p u v c D R T W)
    {F G : Array.Pose} (rel : ∀ z, G z = F (o + move s p u v (z-o))) :
    Array.tether s T W F G :=
  ⟨p,u,v,c,o,D,R,r.read pos sm,tr.read r.axis basis,rel⟩

theorem read_pair (basis : Axes T W) (t : V2)
    (l : facing s a T W (a+t) T W 0 m)
    (r : facing s b (-T) (-W) (b+t) (-T) (-W) 0 m) :
    Slide.Front a (T+m • W) W (a+t) ∧ Slide.Front b (T+m • W) (-W) (b+t) := by
  have right := r.read (axes_neg basis) (axes_neg basis) (by norm_num)
  exact ⟨l.read basis basis (by norm_num),swap_front (by simpa [add_comm] using right)⟩

theorem create_pair (pos : 0 < s) (sm : s ≤ 1/10000) (basis : Axes T W)
    (skew : |m| ≤ 1) (gap : dot2 (W-m • T) t = 0) (a b : V2) :
    facing s a T W (a+t) T W 0 m ∧ facing s b (-T) (-W) (b+t) (-T) (-W) 0 m := by
  constructor
  · apply facing.create pos sm basis (by norm_num) skew
    simp [dot2] at gap ⊢
    linarith
  · apply facing.create pos sm (axes_neg basis) (by norm_num) skew
    simp [dot2] at gap ⊢
    linarith

theorem tie_projection (l : facing s a E N (a+(v-u)) E N 0 1)
    (r : facing s b (-E) (-N) (b+(v-u)) (-E) (-N) 0 1) : Array.Tie (E+N) N u v := by
  obtain ⟨x,y⟩ := read_pair axes_std (v-u) l r
  exact ⟨a,b,by simpa using x,by simpa using y⟩

theorem axes_swapped : Axes N E := by constructor <;> norm_num [dot2,sq2,E,N]

theorem axes_vertical : Axes (-N) E := flip_tangent axes_swapped

theorem tie_vertical (l : facing s a (-N) E (a+(v-u)) (-N) E 0 0)
    (r : facing s b N (-E) (b+(v-u)) N (-E) 0 0) : Array.Tie N E u v := by
  obtain ⟨x,y⟩ := read_pair axes_vertical (v-u) l (by simpa using r)
  exact ⟨a,b,swap_front (by simpa using x),swap_front (by simpa using y)⟩

def lowerPanel (s : ℝ) (a t : V2) (h : ℝ) :=
  facing s a (-N) E (a+(t.1-h,t.2)) (-N) E h 0

def upperPanel (s : ℝ) (a t : V2) (h : ℝ) :=
  facing s a N (-E) (a+(t.1-h,t.2)) N (-E) (-h) 0

theorem lower_panel (pos : 0 < s) (sm : s ≤ 1/10000) (rise : |h| ≤ 1/10)
    (i : |t.1-h| ≤ 1/20) (j : |t.2| ≤ 1/20) :
    lowerPanel s a t h ↔ h ≤ t.1 := by
  rw [lowerPanel,facing_iff (x := -t.2) (y := t.1-h) pos sm axes_vertical rise (by norm_num)
    (by apply Prod.ext <;> simp [E,N]) (by rwa [abs_neg]) (by linarith [(abs_le.mp i).1])]
  exact sub_nonneg

theorem upper_panel (pos : 0 < s) (sm : s ≤ 1/10000) (rise : |h| ≤ 1/10)
    (i : |t.1-h| ≤ 1/20) (j : |t.2| ≤ 1/20) :
    upperPanel s a t h ↔ t.1 ≤ h := by
  rw [upperPanel,facing_iff (x := t.2) (y := h-t.1) pos sm (show Axes N (-E) by simpa using axes_neg axes_vertical)
    (by rwa [abs_neg]) (by norm_num) (by apply Prod.ext <;> simp [E,N])
    j (by linarith [(abs_le.mp i).2])]
  exact sub_nonneg

end VertexDecision.Lock.Plate

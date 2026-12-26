import VertexDecision.Arm

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare
open VertexDecision.Slide (Axes Near)

variable {s : ℝ} {p q u v x y z a : V2} {A : Set V2} {f g k l m : V2 → V2}

def physical (p u v x : V2) := p + (2/5:ℝ) • place u v x

def physicalPin (s : ℝ) (p : V2) (f : V2 → V2) :=
  f 0 = p ∧ ∀ x ∈ tagShape s, ∀ y ∈ tagShape s, (1+s^2)*sq2 (f x-f y) = (2/5:ℝ)^2*sq2 (x-y)

def tagRegion (p u v : V2) (A : Set V2) :=
  ∀ z ∈ A, |dot2 u (z-p)| ≤ 101/200 ∧ |dot2 v (z-p)| ≤ 1/1000 ∧ sq2 (z-p) ≤ (51/100)^2

theorem physical_dist (p : V2) (axes : Axes u v) (x y : V2) :
    sq2 (physical p u v x-physical p u v y) = (2/5:ℝ)^2*sq2 (x-y) := by
  have e : physical p u v x-physical p u v y =
      (2/5:ℝ) • (world p u v x-world p u v y) := by
    apply Prod.ext <;> simp [physical,world] <;> ring
  rw [e,←world_dist (p := p) axes x y]
  simp [sq2,dot2]; ring

theorem pinned.physical (h : pinned s a f) (p : V2) (axes : Axes u v) :
    physicalPin s (Plate.physical p u v a) (Plate.physical p u v ∘ f) := by
  refine ⟨by simp [h.1],?_⟩
  intro x hx y hy
  rw [Function.comp_apply,Function.comp_apply,physical_dist p axes,←h.2 x hx y hy]
  ring

theorem physicalPin.bound (pin : physicalPin s p f) (pos : 0 < s) (sm : s ≤ 1/10000)
    (hz : z ∈ f '' tagShape s) : sq2 (z-p) ≤ (1/5000)^2 := by
  obtain ⟨x,hx,rfl⟩ := hz
  have i := pin.2 _ hx 0 (by simp [tagShape,tagNine])
  rw [pin.1,sub_zero] at i
  obtain ⟨u,v,w⟩ := tag_box pos sm hx
  have a := sq_le_sq' (show -(2*s) ≤ x.1 by linarith [abs_nonneg x.2]) u
  have b := sq_le_sq' (abs_le.mp v).1 (abs_le.mp v).2
  have k := mul_nonneg (sq_nonneg s) (Plane.sq_nonneg (f x-p))
  have c := sq_le_sq' (show -(1/10000) ≤ s by linarith) sm
  have high : sq2 x ≤ 8*s^2 := by unfold sq2 dot2; linarith
  linarith

theorem along_bound {r : ℝ} (h : sq2 x ≤ r^2) (e : sq2 u = 1) (pos : 0 ≤ r) :
    |dot2 u x| ≤ r := by
  apply (sq_le_sq₀ (abs_nonneg _) pos).mp
  rw [sq_abs]
  have w := Plane.gram u x
  rw [e] at w
  linarith [sq_nonneg (Plane.det u x)]

theorem physical_coords (p x : V2) (axes : Axes u v) :
    dot2 u (physical p u v x-p) = 2*x.1/5 ∧ dot2 v (physical p u v x-p) = 2*x.2/5 := by
  obtain ⟨i,j,k⟩ := axes
  simp [physical,place,sq2,dot2] at i j k ⊢
  constructor
  · linear_combination 2/5*x.1*i + 2/5*x.2*k
  · linear_combination 2/5*x.1*k + 2/5*x.2*j

theorem physicalPin.envelope (pos : 0 < s) (sm : s ≤ 1/10000) (axes : Axes u v)
    (pin : physicalPin s (physical p u v a) f)
    (apex : a = short s ∨ a = -(short s) ∨ a = long s) :
    tagRegion p u v (f '' tagShape s) := by
  obtain ⟨_,tiny,_,_,lo,hi,_⟩ := grade_range pos sm
  have ax : |2*a.1/5| ≤ 1/2 ∧ |2*a.2/5| ≤ 1/5000 := by
    rcases apex with rfl|rfl|rfl <;>
      simp only [long,short,Prod.fst_neg,Prod.snd_neg,abs_le] <;>
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have co := physical_coords p a axes
  intro z hz
  have bound := pin.bound pos sm hz
  have step (w : V2) (e : sq2 w = 1) :
      |dot2 w (z-p)| ≤ 1/5000 + |dot2 w (physical p u v a-p)| := by
    have eq : dot2 w (z-p) = dot2 w (z-physical p u v a) + dot2 w (physical p u v a-p) := by
      simp [dot2]; ring
    rw [eq]
    exact (abs_add_le _ _).trans (add_le_add_left (along_bound bound e (by norm_num)) _)
  have a := step u axes.first
  have b := step v axes.second
  rw [co.1] at a
  rw [co.2] at b
  have h : |dot2 u (z-p)| ≤ 101/200 := by linarith [ax.1]
  have j : |dot2 v (z-p)| ≤ 1/1000 := by linarith [ax.2]
  refine ⟨h,j,?_⟩
  have flip (w : V2) : dot2 (z-p) w = dot2 w (z-p) := by unfold dot2; ring
  rw [← axes.square,flip,flip]
  linarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2, sq_le_sq' (abs_le.mp j).1 (abs_le.mp j).2]

theorem tag_envelopes (pos : 0 < s) (sm : s ≤ 1/10000) (p : V2) (axes : Axes u v)
    (i : pinned s (short s) k) (j : pinned s (-(short s)) l) (w : pinned s (long s) m) :
    tagRegion p u v ((physical p u v ∘ k) '' tagShape s) ∧
    tagRegion p u v ((physical p u v ∘ l) '' tagShape s) ∧
    tagRegion p u v ((physical p u v ∘ m) '' tagShape s) :=
  ⟨(i.physical p axes).envelope pos sm axes (.inl rfl),
    (j.physical p axes).envelope pos sm axes (.inr (.inl rfl)),
    (w.physical p axes).envelope pos sm axes (.inr (.inr rfl))⟩

theorem tagRegion.near (e : tagRegion p u v A) (pt : z ∈ A) : Near (51/100) (z-p) := by
  have x := along_bound (e z pt).2.2 axes_std.first (by norm_num)
  have y := along_bound (e z pt).2.2 axes_std.second (by norm_num)
  exact ⟨by simpa [E,dot2] using x,by simpa [N,dot2] using y⟩

theorem tagRegion.across (e : tagRegion p E N A) (pt : z ∈ A) :
    |z.1-p.1| ≤ 101/200 ∧ |z.2-p.2| ≤ 1/1000 := by
  obtain ⟨x,y,_⟩ := e z pt
  simpa [dot2,E,N] using And.intro x y

theorem tagRegion.vertical (e : tagRegion p N E A) (pt : z ∈ A) :
    |z.1-p.1| ≤ 1/1000 ∧ |z.2-p.2| ≤ 101/200 := by
  obtain ⟨x,y,_⟩ := e z pt
  simpa [dot2,E,N] using And.intro y x

theorem tagRegion.neg (e : tagRegion p (-u) (-v) A) : tagRegion p u v A := by
  intro z hz
  have eq (w : V2) : dot2 (-w) (z-p) = -dot2 w (z-p) := by simp [dot2]; ring
  simpa only [eq,abs_neg] using e z hz

end VertexDecision.Lock.Plate

import VertexDecision.DiskShortRoofPocket

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

variable {M B r a : ℝ} {p l x y : V2} {S T : Set V2}

def preserve (R : V2 → V2) :=
  (∀ x y, R x - R y = x-y) ∨ (∀ x y, R x - R y = y-x)

variable {R F : V2 → V2}

theorem preserve.ident : preserve id := .inl fun _ _ => rfl

theorem preserve.comp (r : preserve R) (f : preserve F) : preserve (R ∘ F) := by
  rcases r with r|r <;> rcases f with f|f
  · exact .inl fun x y => (r _ _).trans (f x y)
  · exact .inr fun x y => (r _ _).trans (f x y)
  · exact .inr fun x y => (r _ _).trans (f y x)
  exact .inl fun x y => (r _ _).trans (f y x)

theorem preserve.norm (r : preserve R) (x y : V2) : ‖R x-R y‖ = ‖x-y‖ := by
  rcases r with r|r
  · rw [r]
  rw [r,norm_sub_rev]

theorem preserve.inj (r : preserve R) : Function.Injective R := by
  intro x y e
  have a := r.norm x y
  rw [e,sub_self,norm_zero] at a
  exact sub_eq_zero.mp (norm_eq_zero.mp a.symm)

def invert (a p x : V2) := p + (a - x)
def shift (a p x : V2) := p + (x - a)

theorem invert_ok (a p : V2) : preserve (invert a p) :=
  .inr (fun x y => by unfold invert; abel)

theorem shift_ok (a p : V2) : preserve (shift a p) :=
  .inl (fun x y => by unfold shift; abel)

@[simp] theorem invert_start (a p : V2) : invert a p a = p := by simp [invert]
@[simp] theorem shift_start (a p : V2) : shift a p a = p := by simp [shift]

theorem roof.le (h : roof M x y) (big : 10000 ≤ M) :
    y.2 ≤ x.2 ∧ (y.2 = x.2 → y = x) := by
  have mp : 0 < M := by linarith only [big]
  simpa [DiskStrict.Exposed,dot2] using h 0 (by rw [abs_zero]; positivity)

structure Port (M B : ℝ) where
  area : Set V2
  a : V2
  b : V2
  bridge : DiskStrict.Bridge area a b M
  short : ∀ y ∈ area, ‖y-b‖ ≤ B

variable {e : Port M B} {j : Jar M t o}

theorem small (big : 10000 ≤ M) (bp : 0 < B) (large : 4*M*B ≤ t) :
    B < 3*t/8 := by linarith only [large,mul_le_mul_of_nonneg_right big bp.le,bp]

theorem Port.lower (e : Port M B) (y : V2) (hy : y ∈ e.area) :
    e.b.2-y.2 ≤ B := by
  have r := (norm_snd_le (y-e.b)).trans (e.short y hy)
  rw [Prod.snd_sub,Real.norm_eq_abs] at r
  linarith only [(abs_le.mp r).1]

theorem Port.upper (e : Port M B) (y : V2) (hy : y ∈ e.area) :
    y.2-e.b.2 ≤ B := by
  have r := (norm_snd_le (y-e.b)).trans (e.short y hy)
  rw [Prod.snd_sub,Real.norm_eq_abs] at r
  exact (abs_le.mp r).2

theorem Port.approach (e : Port M B) {y x a : V2} (hy : y ∈ e.area)
    (eq : y = invert a e.b x) (cover : roof M a x ∨ x.2+3*t/8 < a.2)
    (small : B < 3*t/8) : x = a := by
  rcases cover with u|u
  · obtain ⟨k,h,g⟩ := e.bridge.ceiling
    have r := u k h
    refine r.2 (r.1.antisymm ?_)
    have l := g _ hy
    rw [eq] at l
    simp only [invert,dot2,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub] at l ⊢
    linarith only [l]
  have l := e.upper y hy
  rw [eq] at l
  simp only [invert,Prod.snd_add,Prod.snd_sub] at l
  linarith only [l,u,small]

theorem Port.back (e : Port M B) {y x a : V2} (hy : y ∈ e.area)
    (eq : x = invert e.b a y) (cover : roof M a x ∨ x.2+3*t/8 < a.2)
    (small : B < 3*t/8) : x = a := by
  refine e.approach hy ?_ cover small
  rw [eq]
  unfold invert
  abel

theorem Jar.holds (j : Jar M t o) (y : V2) (hy : y ∈ j.full) (big : 10000 ≤ M) (tp : 0 < t) :
    y.2 ≤ (j.atPin o).2 ∧ (y.2 = (j.atPin o).2 → y = j.atPin o) := by
  rcases j.top y hy with h|h
  · exact h.le big
  exact ⟨by linarith only [h,tp],fun e => by linarith only [e,h,tp]⟩

structure Shell {B : ℝ} (j : Jar M t o) where
  extra : Set V2
  pole : V2
  contains : pole ∈ j.full ∪ extra
  close : ‖pole-j.atPin o‖ ≤ B
  short : ∀ x ∈ extra, ‖x-j.atPin o‖ ≤ B
  high : ∀ x ∈ extra, x.2 ≤ pole.2
  order : (j.atPin o).2 ≤ pole.2

def bare (j : Jar M t o) (bp : 0 < B) : Shell (B:=B) j :=
  ⟨∅,j.atPin o,.inl (j.cover o),by simpa using bp.le,by simp,by simp,le_rfl⟩

def joined (j : Jar M t o) (e : Port M B) : Shell (B:=B) j where
  extra := invert e.b (j.atPin o) '' e.area
  pole := invert e.b (j.atPin o) e.a
  contains := .inr ⟨_,e.bridge.start,rfl⟩
  close := by
    simpa only [invert_start] using ((invert_ok e.b (j.atPin o)).norm e.a e.b).trans_le
      (e.short _ e.bridge.start)
  short := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [invert_start] using ((invert_ok e.b (j.atPin o)).norm x e.b).trans_le (e.short _ hx)
  high := by
    rintro _ ⟨x,hx,rfl⟩
    simp only [invert,Prod.snd_add,Prod.snd_sub]
    linarith only [e.bridge.floor x hx]
  order := by
    simp only [invert,Prod.snd_add,Prod.snd_sub]
    linarith only [e.bridge.floor _ e.bridge.finish]

theorem joint (j : Jar M t o) (e : Port M B) (short : B < 3*t/8) :
    j.full ∩ (joined j e).extra = {j.atPin o} ∧ (joined j e).pole ∉ j.full := by
  have a : j.full ∩ (joined j e).extra = {j.atPin o} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
      ⟨j.cover o,_,e.bridge.finish,invert_start _ _⟩)
    rintro x ⟨h,⟨y,hy,rfl⟩⟩
    exact e.back hy rfl (j.top _ h) short
  refine ⟨a,fun h => ?_⟩
  have z : (joined j e).pole ∈ j.full ∩ (joined j e).extra := ⟨h,_,e.bridge.start,rfl⟩
  rw [a,Set.mem_singleton_iff] at z
  exact e.bridge.diff ((invert_ok _ _).inj (z.trans (invert_start e.b (j.atPin o)).symm))

end VertexDecision.DiskSection.ShortBand.Profile.Roof

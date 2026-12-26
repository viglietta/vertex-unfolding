import VertexDecision.SplitWings

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare

structure Wing (S : V3 → Prop) (p q : V3) (i : Bool) (o : V2) (B : ℝ) (f : V3 → V2) : Prop where
  metric : ∀ x y, S x → S y → sq2 (f x-f y) = sq3 (x-y)
  foot : S p
  tip : S q
  origin : f p = o
  west : ∀ x, S x → (f x).1 ≤ o.1
  away : ∀ x, S x → 0 ≤ side i o (f x)
  high : B ≤ side i o (f q)
  support : ∀ x, S x → side i o (f x) ≤ side i o (f q)

variable {F : Strip} {C : Frame} {d α h r ε B : ℝ} {a x : V2} {S : V3 → Prop}

theorem Safe.wing (g : Safe C d α h r ε) (w : C.length ≤ 1) (k : h ≤ 1/2)
    (l : Rail a α) (b : 1 ≤ B) (z : 4*(B+1) ≤ a.2)
    (i : Bool) (o : V2) (foot : S (C.position d a)) (tip : S (atEnd C d α h r i))
    (profile : ∀ v, S v → v = C.position d a ∨ ∃ x, Lip α h r x ∧ C.position d x = v) :
    ∃ f, Wing S (C.position d a) (atEnd C d α h r i) i o B f := by
  obtain ⟨F,G,c,u⟩ := g.copy
  let f (x : V3) := spread i o (G x-F.map a)
  have range (v : V3) (m : S v) : v ∈ Set.range (C.position d) := by
    rcases profile v m with rfl|⟨x,_,rfl⟩
    · exact ⟨a,rfl⟩
    · exact ⟨x,rfl⟩
  have h₀ : f (C.position d a) = o := by simp [f,c.take,spread_zero]
  have field (v : V3) (m : S v) : (f v).1 ≤ o.1 ∧ 0 ≤ side i o (f v) := by
    rcases profile v m with rfl|⟨x,p,rfl⟩
    · rw [h₀]; simp [side]
    have t := far u (c.width.trans w) k g.near l b z p i o
    rw [show f (C.position d x) = spread i o (F.map x-F.map a) by simp only [f,c.take]]
    exact ⟨t.1,(by linarith : 0 ≤ B).trans t.2⟩
  refine ⟨f,?_,foot,tip,h₀,fun v t => (field v t).1,fun v t => (field v t).2,?_,?_⟩
  · intro x y hx hy
    unfold f
    rw [spread_distance,sub_sub_sub_cancel_right]
    exact c.metric range x y hx hy
  · have p : Lip α h r (slotPoint i i α h r) :=
      .inr (.inr ⟨_,g.small.shifts i i,rfl⟩)
    simp only [f,atEnd,c.take]
    exact (far u (c.width.trans w) k g.near l b z p i o).2
  · intro v m
    obtain ⟨x,n,rfl⟩ : ∃ x, Profile α h r x ∧ C.position d x = v := by
      rcases profile v m with rfl|⟨x,p,rfl⟩
      · exact ⟨a,.inl l,rfl⟩
      · exact ⟨x,.inr p,rfl⟩
    simp only [f,spread_side,atEnd,c.take]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have j := u.support i (by linarith [g.near] : 8*ε ≤ 1) le_rfl n
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at j ⊢
    linarith

end VertexDecision.Cap.WallLine

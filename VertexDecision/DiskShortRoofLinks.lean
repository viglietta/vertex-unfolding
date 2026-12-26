import VertexDecision.DiskShortRoofRoots

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

structure Design (M B : ℝ) where
  region : Set V2
  endPt : Bool → V2
  pair : Cell.Almost region (endPt false) (endPt true) (1/(1000*M))
  distinct : endPt false ≠ endPt true
  small : ∀ b x, x ∈ region → sq2 (x-endPt b) ≤ B^2

def rigid (R : V2 → V2) :=
  (∀ a b, sq2 (R a-R b) = sq2 (a-b)) ∧
  (∀ u v w, Cell.turn (R u) (R v) (R w) = Cell.turn u v w) ∧
  (∀ S, convexHull ℝ (R '' S) = R '' convexHull ℝ S) ∧ Function.Injective R

theorem rigid.comp {R F : V2 → V2} (r : rigid R) (f : rigid F) : rigid (R ∘ F) :=
  ⟨fun _ _ => (r.1 _ _).trans (f.1 _ _),fun _ _ _ => (r.2.1 _ _ _).trans (f.2.1 _ _ _),
    fun S => by rw [Set.image_comp,r.2.2.1,f.2.2.1,Set.image_comp],r.2.2.2.comp f.2.2.2⟩

theorem rigid.turn (T : Turn) (x : V2) : rigid (T.move x) :=
  ⟨T.rigid _,T.oriented _,T.hull _,T.injective _⟩

theorem preserve.rigid {R : V2 → V2} (r : preserve R) : Roof.rigid R := by
  rcases r with h|h
  · have eq : R = (Turn.mk 1 0 (by norm_num)).move (-R 0) := by
      funext v
      have e := h v 0
      rw [sub_zero] at e
      rw [show R v = v + R 0 from sub_eq_iff_eq_add.mp e]
      ext <;> simp [Turn.move,Turn.act]
    rw [eq]
    exact rigid.turn _ _
  have eq : R = half.move (R 0) := by
    funext v
    rw [half_move]
    have e := h v 0
    rw [zero_sub] at e
    rw [sub_eq_iff_eq_add.mp e]
    abel
  rw [eq]
  exact rigid.turn _ _

theorem Design.swapped (s : Design M B) (b : Bool) :
    Cell.Almost s.region (s.endPt b) (s.endPt (!b)) (1/(1000*M)) ∧
      s.endPt b ≠ s.endPt (!b) := by
  cases b
  · exact ⟨s.pair,s.distinct⟩
  obtain ⟨n,m,f,g,k,z⟩ := s.pair
  have dot : dot2 m n = dot2 n m := by simp [dot2,mul_comm]
  have det : Plane.det m n = -Plane.det n m := by unfold Plane.det; ring
  exact ⟨⟨m,n,g,f,dot ▸ k,by rwa [dot,det,abs_neg]⟩,s.distinct.symm⟩

theorem Design.align (s : Design M B) (bp : 0 < B) (b : Bool) :
    ∃ (p : Port M B) (R : V2 → V2), rigid R ∧
      p.area = R '' s.region ∧ R (s.endPt b) = p.a ∧ R (s.endPt (!b)) = p.b := by
  obtain ⟨⟨n,m,f,g,d,e⟩,ne⟩ := s.swapped b
  obtain ⟨T,k,small,l,h⟩ := DiskStrict.stand (u:=s.endPt b) d e
  let R := T.move (s.endPt b)
  have a := rigid.turn T (s.endPt b)
  have bar : DiskStrict.Bridge (R '' s.region) (R (s.endPt b)) (R (s.endPt (!b))) M := by
    refine ⟨⟨_,f.1,rfl⟩,⟨_,g.1,rfl⟩,a.2.2.2.ne ne,?_,k,small,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact l _ _ (f.2.2 _ hx)
    rintro _ ⟨x,hx,rfl⟩
    exact h _ _ (g.2.2 _ hx)
  refine ⟨⟨_,_,_,bar,?_⟩,R,a,rfl,rfl,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact norm_sq ((a.1 _ _).trans_le (s.small _ _ hx)) bp.le

end VertexDecision.DiskSection.ShortBand.Profile.Roof

import Flare.Separation

noncomputable section

namespace Flare.Stack.Body

open Sections

private theorem edge_on_panel :
    ∀ f, ∀ a ∈ vertices f, ∀ b ∈ vertices f, darts a b ∨ darts b a →
      (a,b) ∈ edges f ∨ (b,a) ∈ edges f := by decide

private theorem side_support {n : ℕ} (m : Body n) (v : Vertex n) (f : Panel)
    (a b : Corner) (h : (a,b) ∈ edges f) :
    ∃ l : Form, l.atPt (m.pointAt (v,a)) = 0 ∧ l.atPt (m.pointAt (v,b)) = 0 ∧
      ∀ c, Uses m.b.o (.inr (v,f)) c → c ≠ (v,a) → c ≠ (v,b) → 0 < l.atPt (m.pointAt c) := by
  obtain ⟨l,ha,hb,hc⟩ := (m.param v).placed_support (m.frame v) f (a,b) h
  simp only [← m.placed] at ha hb hc
  refine ⟨l,ha,hb,?_⟩
  intro c hcf ca cb
  apply hc (m.pointAt c) _ (m.injective.ne ca) (m.injective.ne cb)
  rw [← m.panel,m.encoded]
  exact ⟨c,hcf,rfl⟩

theorem panel_edge {n : ℕ} (m : Body n) (v : Vertex n) (f : Sections.Panel)
    (a b : Slot n) (adj : Adjoins m.b.o a b)
    (ha : Uses m.b.o (.inr (v,f)) a) (hb : Uses m.b.o (.inr (v,f)) b) :
    ∃ l : Sections.Form, l.atPt (m.pointAt a) = 0 ∧ l.atPt (m.pointAt b) = 0 ∧
      ∀ c, Uses m.b.o (.inr (v,f)) c → c ≠ a → c ≠ b → 0 < l.atPt (m.pointAt c) := by
  obtain ⟨w,x⟩ := a
  obtain ⟨z,y⟩ := b
  change v = w ∧ x ∈ vertices f at ha
  change v = z ∧ y ∈ vertices f at hb
  obtain ⟨rfl,hx⟩ := ha
  obtain ⟨rfl,hy⟩ := hb
  rcases adj with ⟨_,d⟩|⟨_,_,eq,_⟩
  · rcases edge_on_panel f x hx y hy d with h|h
    · exact side_support m _ f x y h
    · obtain ⟨l,ly,lx,hc⟩ := side_support m _ f y x h
      exact ⟨l,lx,ly,fun c hcf ca cb => hc c hcf cb ca⟩
  · exact (neighbor_ne _ _ eq).elim

end Flare.Stack.Body

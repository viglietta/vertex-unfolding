import VertexDecision.DiskShortRoofClear

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

namespace Stock
variable [Fintype D] (s : Stock m M B t' N) {x : V2} {e j : E}

local notation "L" => s.wire m.s
local notation "G" => s.garden

theorem head_pin (e : E) : s.fit e (s.wire e).a = s.loc (source m e) := by
  by_cases ne : e = m.s
  · subst e
    rw [fit,ite_eq_left rfl,sroot,loc,(G).root_seat]
    rfl
  have eq : (G).pole (target m e) = invert (s.wire e).b ((G).mark (target m e)) (s.wire e).a := by
    rw [Garden.pole,s.loaded ne]
    rfl
  rw [fit,ite_eq_right ne,Function.comp_apply,← eq]
  exact (G).touch L (source_go ne)

theorem tail_pin (e : E) : s.fit e (s.wire e).b = s.loc (opp (source m e)) := by
  by_cases ne : e = m.s
  · subst e
    rw [fit,ite_eq_left rfl,sroot]
    exact ((G).root_seat L true).symm
  have eq : (G).mark (target m e) = (G).pin (opp (source m e)) :=
    congrArg (s.jar (target m e)).atPin (congrArg s.slot (targets ne))
  rw [fit,ite_eq_right ne,Function.comp_apply,invert_start,eq]
  rfl

theorem meets (v : End E) : s.loc v ∈ s.part v.1 := by
  have a : v = source m v.1 ∨ v = opp (source m v.1) := by
    rcases v with ⟨i,b⟩
    simp only [source,opp]
    cases b <;> split <;> simp
  rcases a with e|e
  · exact ⟨_,(s.wire _).bridge.start,(s.head_pin _).trans (congrArg s.loc e.symm)⟩
  exact ⟨_,(s.wire _).bridge.finish,(s.tail_pin _).trans (congrArg s.loc e.symm)⟩

theorem attach (ne : e ≠ m.s) (hx : x ∈ s.part e) (hy : x ∈ s.disk (target m e)) :
    x = s.loc (opp (source m e)) := by
  obtain ⟨u,h₁,h₂⟩ := s.in_wire ne hx
  obtain ⟨v,h₃,h₄⟩ := hy
  have eq := ((G).intact L _).inj (h₄.trans h₂.symm)
  subst v
  have j := (joint (s.jar (target m e)) (s.wire e) ((G).short (target m e))).1
  rw [← s.loaded ne] at j
  have u1 : u = (G).mark (target m e) :=
    Set.mem_singleton_iff.mp (j ▸ (show u ∈ (s.jar (target m e)).full ∩
        ((G).chip (target m e)).extra from ⟨h₃,h₁⟩))
  rw [← s.tail_pin,fit,ite_eq_right ne,Function.comp_apply,invert_start,← h₂,u1]

theorem mixed (hx : x ∈ s.part e) (hy : x ∈ s.disk d) :
    ∃ b : Bool, d = m.G.port (e,b) ∧ x = s.loc (e,b) := by
  by_cases ne : e = m.s
  · subst e
    rw [s.root_eq] at hx
    obtain ⟨b,r,t⟩ := (G).middle L (s.in_place hy) hx
    exact ⟨b,r,t.trans ((G).root_seat L b).symm⟩
  by_cases eq : target m e = d
  · subst d
    exact ⟨(opp (source m e)).2,rfl,s.attach ne hx hy⟩
  rcases (G).separate L eq (s.on_wire ne hx) (s.in_place hy) with
    ⟨v,h,_,rfl,rfl⟩|⟨v,h,rfl,k,rfl⟩
  · exact (s.no_pole h hy).elim
  have a : e = v.1 := target_inj ne h.1 (k.trans (target_of h).symm)
  subst e
  exact ⟨v.2,rfl,rfl⟩

end Stock

end VertexDecision.DiskSection.ShortBand.Profile.Roof

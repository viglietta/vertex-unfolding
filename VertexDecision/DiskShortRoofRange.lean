import VertexDecision.DiskShortRoofFrame

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

variable [Fintype D] (G : Garden m M B t' N) (L : Port M B)
namespace Garden

theorem first_chip (d : D) : G.pole d ∈ G.area d := (G.chip d).contains

theorem pin_on (v : End E) : G.pin v ∈ G.area (m.G.port v) :=
  .inl ((G.jar _).cover _)

theorem above (d : D) : (G.mark d).2 ≤ (G.pole d).2 := (G.chip d).order

theorem high (d : D) (y : V2) (hy : y ∈ G.area d) : y.2 ≤ (G.pole d).2 := by
  rcases hy with hy|hy
  · exact ((G.jar d).holds y hy G.big (G.tp d)).1.trans (G.above d)
  exact (G.chip d).high y hy

theorem within (d : D) (y : V2) (hy : y ∈ G.area d) :
    ‖y-G.pole d‖ ≤ 162001*M*t' d := by
  have w : B ≤ M*t' d := by
    linarith only [G.short d,G.tp d,mul_le_mul_of_nonneg_right G.big (G.tp d).le]
  have z : ‖y-G.mark d‖ ≤ 162000*M*t' d := by
    rcases hy with hy|hy
    · exact (G.jar d).bounded y hy
    exact ((G.chip d).short y hy).trans (by linarith only [w,G.base])
  have k : ‖G.pole d-G.mark d‖ ≤ B := (G.chip d).close
  apply (norm_sub_le_norm_sub_add_norm_sub _ (G.mark d) _).trans
  rw [norm_sub_rev (G.mark d)]
  linarith only [z,w,k]

theorem clearance (h : outward m v) {y : V2} (hy : y ∈ near (t' (m.G.port v)) (G.pin v)) :
    y.2+3*t' (m.G.port v)/8 < (G.mark (m.G.port v)).2 := by
  refine (G.jar _).free _ ?_ _ hy
  exact fun e => (outgoing h).2 (congrArg Prod.fst (G.distinct _ _ (arrive _ _) e.symm))

theorem small_zone (h : outward m v) {y : V2} (hy : y ∈ near (t' (m.G.port v)) (G.pin v)) :
    y ∉ (G.chip (m.G.port v)).extra := by
  intro e
  have a := (G.chip _).short _ e
  have z := (norm_snd_le (y-G.mark (m.G.port v))).trans a
  rw [Prod.snd_sub,Real.norm_eq_abs] at z
  linarith only [G.short (m.G.port v),G.clearance h hy,(abs_le.mp z).1]

theorem panel (h : outward m v) {y : V2} (hy : y ∈ near (t' (m.G.port v)) (G.pin v))
    (in_area : y ∈ G.area (m.G.port v)) (le : (G.pin v).2 ≤ y.2) : y = G.pin v := by
  have a := (G.jar _).high _ (G.fair v) _ hy (in_area.resolve_right (G.small_zone h hy))
  exact a.2 (a.1.antisymm le)

include G in
theorem shrink (h : outward m v) :
    162002*M*t' (m.G.port (opp v)) ≤ t' (m.G.port v)/8 := by
  have b : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast G.count
  have d := mul_le_mul_of_nonneg_right b (mul_pos G.mp (G.tp (m.G.port (opp v)))).le
  have c := G.timing.drop _ _ (addressed m _) (outgoing h)
  rw [arrive] at c
  linarith only [c,d,mul_pos G.mp (G.tp (m.G.port (opp v)))]

end Garden

end VertexDecision.DiskSection.ShortBand.Profile.Roof

import VertexDecision.UniversalDistrictStation

noncomputable section
namespace VertexDecision.Universal.District
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate Member LeadsOf Address Parts endpiece)
open Distance (Routed Box Bounded near_iff)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End (Range)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Sheet u h Q → Motion} {L : ℚ}
    {z : Slot} {i : Fin 8} {t : Build.Test} {k : Lattice.Parts Q}
    {A B : Set V2} {p x y c l r : V2} {b up key : Bool}
    {s d δ : ℝ} {S : LeadsOf u h Q}

open PhysicalHinge (Direct shift shift_view Installed)
open UniversalWrite (Spread)
open VertexDecision.Universal.Lattice (StationPart blockAt Leads)
variable {large : 10^9 ≤ u} {big : 40000 ≤ L} {a : Address Q} {g : Device.supported a}
    {Z : StationPart a → Pose} {v : StationPart a → V2}

theorem unique_pin (g : Device.supported a) {q r : Pin (StationPart a)}
    (f : q ∈ (blockAt u h a).data.pins) (e : r ∈ (blockAt u h a).data.pins)
    (same : (r.src = q.src ∧ r.dst = q.dst) ∨ (r.src = q.dst ∧ r.dst = q.src)) :
    r = q := by
  rcases a with ⟨⟨⟨z,i,b⟩,d,s,c⟩,w⟩
  change d = .hinge ∨ ∃ t, d = .check t at g
  rcases g with rfl|⟨t,rfl⟩
  · change Pin Member at q r
    change q ∈ (Member.block u (Lattice.firstTip u z)).data.pins at f
    change r ∈ (Member.block u (Lattice.firstTip u z)).data.pins at e
    simp only [Member.block,List.mem_cons,List.not_mem_nil,or_false] at f e
    rcases f with rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl <;>
      first | rfl | simp at same
  exact (List.not_mem_nil f).elim

theorem Plan.joint (P : Plan D h large big g Z v) (q : Pin (StationPart a))
    (e : q ∈ (blockAt u h a).data.pins) (ne : q.src ≠ q.dst) :
    convexHull ℝ (fieldSet h large big g Z q.src) ∩ convexHull ℝ (fieldSet h large big g Z q.dst) =
      {(Z q.src).view (read u q.left)} := by
  have c : Contact h Z q.src q.dst ((Z q.src).view (read u q.left)) :=
    ⟨q,e,.inl ⟨rfl,rfl⟩,rfl⟩
  rcases P.clean _ _ ne with x|w
  · ext y
    rw [x]
    constructor
    · rintro ⟨r,f,same,d⟩
      have := unique_pin g e f same
      subst r
      exact d.symm
    rintro (rfl : y = _)
    exact c
  exact (w.1 _ c).elim

theorem Plan.free (P : Plan D h large big g Z v) (j k : StationPart a) (ne : j ≠ k)
    (f : ¬ (blockAt u h a).data.adj j k) :
    Disjoint (convexHull ℝ (fieldSet h large big g Z j)) (convexHull ℝ (fieldSet h large big g Z k)) ∨
      Spread (fieldSet h large big g Z j) (fieldSet h large big g Z k) (v j) (v k) := by
  rcases P.clean j k ne with x|w
  · left
    apply Set.disjoint_left.mpr
    intro y l r
    obtain ⟨q,e,c,_⟩ := (x y).mp ⟨l,r⟩
    exact f ⟨q,e,c⟩
  exact .inr w.2

end VertexDecision.Universal.District

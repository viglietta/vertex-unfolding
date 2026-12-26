import VertexDecision.UniversalDistanceFormula

noncomputable section
namespace VertexDecision.Universal.Mouth
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open Distance (samples Box)
open VertexDecision.Universal.Wire (way goal orig)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {p q : Pt} {x : V2}

theorem link_box (hu : 0 < u) (a : step p q) :
    Box (realPt (p+q)) (1/8) (samples u (Trunk.link u p q)) := by
  have d := unit_component (Trunk.axis a)
  simp only [abs_le,realPt,Prod.fst_sub,Prod.snd_sub,Int.cast_sub] at d
  have v := Lattice.grid_ok u (p+q)
  have z := (Lattice.fortieths_ok u 3).along (q-p)
  have t := (Lattice.fortieths_ok u 2).along (Trunk.transverse (q-p))
  obtain ⟨l,r⟩ := Trunk.ends u p q
  apply Distance.samples_box
  intro k hk
  rw [← Distance.near_iff]
  simp only [Trunk.link,Trunk.frame,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [l.read_eq hu,r.read_eq hu,((v.sub z).sub t).read_eq hu,((v.add z).sub t).read_eq hu,
      ((v.add z).add t).read_eq hu,((v.sub z).add t).read_eq hu] <;>
    simp [Slide.Near,realPt,Trunk.transverse,abs_le,-abs_mul] <;> repeat' apply And.intro
  all_goals linarith only [d]

def guard (r : RodKind) (w : Pt) (b : ℤ) : Prop :=
  match r with
  | .compare => 23 ≤ 8*w.2-b
  | .bar => 487 ≤ 8*w.2-b
  | .hinge => 23 ≤ 8*w.2-b ∨ (7 ≤ 8*w.2-b ∧ 48 ≤ 8*w.1-b)

instance (r : RodKind) (w : Pt) (b : ℤ) : Decidable (guard r w b) := by
  cases r <;> unfold guard <;> infer_instance

theorem path (r : RodKind) (b : Bool) (i : Fin (Wire.extent r)) :
    guard r (way r b i.val + way r b i.val) 8 ∧
    guard r (orig r b i.val + way r b i.val) 1 := by
  revert i
  cases r <;> cases b <;> decide +kernel

theorem joint (r : RodKind) (b k : Bool) :
    guard r (way r b (VertexDecision.Universal.Wire.last r k).val + goal r k) 1 := by
  cases r <;> cases b <;> cases k <;> decide

end VertexDecision.Universal.Mouth

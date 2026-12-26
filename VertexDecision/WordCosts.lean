import VertexDecision.ReadSurfaceFee
import VertexDecision.ReadBodyFee
import VertexDecision.BothDirections

noncomputable section
namespace VertexDecision.Binary
open Trace.Build
set_option maxHeartbeats 180000

def inputOutput (d : Constants) (x : Word) :=
  parseCost x + work d x + (lower d x).length

def inputOutputBase (d : Constants) := 28 + (timeBase d + atlasBase) + 4*fileBase d

def reverseWork (x : Word) := surfaceCost x + (surface x).work + (upper x).length
def reverseBase := 8 + Table.upperSteps 1 + 9*(Table.upperLength 1)^2

theorem add_costs {n a b c A B C i j k : ℕ} (ha : a ≤ A*(n+2)^i)
    (hb : b ≤ B*(n+2)^j) (hc : c ≤ C*(n+2)^k) (x : i ≤ k) (y : j ≤ k) :
    a+b+c ≤ (A+B+C)*(n+2)^k := by
  rw [add_mul,add_mul]
  have p : 1 ≤ n+2 := by omega
  exact Nat.add_le_add (Nat.add_le_add
    (ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p x)))
    (hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p y)))) hc

theorem Forward.full {d : Constants} {x : Word} (h : Forward d x) :
    inputOutput d x ≤ inputOutputBase d*(x.length+2)^46 :=
  add_costs (parse_bound x) h.steps h.size (by decide) (by decide)

theorem reverse_bound {x : Word} (v : valid x) :
    reverseWork x ≤ reverseBase*(x.length+2)^10 := by
  obtain ⟨_,s,l⟩ := upper_ok v
  have e : x.length ≤ x.length+2 := by omega
  have f : surfaceCost x ≤ 8*(x.length+2)^1 :=
    (surface_bound x).trans (by rw [pow_one]; omega)
  exact add_costs f (s.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 4)))
    (l.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 10))) (by decide) (by decide)

theorem charged_maps :
    (∃ d, ∀ x, Forward d x ∧ inputOutput d x ≤ inputOutputBase d*(x.length+2)^46) ∧
    (∀ x, valid x → (unfolds x ↔ sat (upper x)) ∧
      reverseWork x ≤ reverseBase*(x.length+2)^10) := by
  obtain ⟨d,h⟩ := both_directions.1
  exact ⟨⟨d,fun x => ⟨h x,(h x).full⟩⟩,fun _ p => ⟨(upper_ok p).1,reverse_bound p⟩⟩

end VertexDecision.Binary

import VertexDecision.BinaryReduction
import VertexDecision.Intermediate
import VertexDecision.AtlasChart

noncomputable section
namespace VertexDecision.Trace.Build
open Cap RealSystem
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 390000

variable {V : Type} [Fintype V] [Enumeration V]

def atlasResult (t : ETR.Formula V) :=
  Atlas.generate Atlas.atlas Atlas.glue (Atlas.graph (Reduction.generate t).equations)

def atlasBase := Atlas.rate 1 * area 1^3

theorem atlas_budget {s : ℕ} (h : 1 ≤ s) :
    Atlas.rate (area s) ≤ atlasBase*s^6 := by
  have e := Nat.mul_le_mul_left (Atlas.rate 1) (Nat.pow_le_pow_left (area_growth h) 3)
  rw [mul_pow,← pow_mul,← mul_assoc] at e
  exact Nat.le_trans (Atlas.rate_growth (positive_area s)) e

def AtlasOK (t : ETR.Formula V) :=
  let z := (Reduction.generate t).equations
  let f := atlasResult t
  (∀ u, (Atlas.atPanel f.1 (Atlas.ident z u)).1 = some (Atlas.panel z u)) ∧
  (∀ x : (printKit z).Flag,
    (Atlas.fetch f.1 (Atlas.ident z x.1) (Atlas.key z x)).1 = some (Atlas.vertex z x)) ∧
  ∀ (d : Constants) (x : (printKit z).Flag),
    Atlas.position f.1 (Atlas.ident z x.1) (Atlas.key z x) = (front t d).1.1 x

theorem atlas_ok (t : ETR.Formula V) :
    AtlasOK t ∧ (atlasResult t).2 ≤ atlasBase*(inputLength t)^6 := by
  obtain ⟨a,b,c,e⟩ := Atlas.emitted t
  refine ⟨⟨b,c,?_⟩,a.trans (atlas_budget (Nat.succ_pos _))⟩
  intro d x
  rw [(front_ok t d).1]
  exact e d x

end VertexDecision.Trace.Build

namespace VertexDecision.Binary
open Trace.Build

def work (d : Constants) (x : Word) :=
  lowerWork d x + (atlasResult (parse x).2).2

def width (d : Constants) (x : Word) :=
  Scan.widthBound d.bits (area (inputLength (parse x).2))

structure Forward (d : Constants) (x : Word) : Prop where
  promise : restricted (lower d x)
  equivalent : sat x ↔ unfolds (lower d x)
  size : (lower d x).length ≤ 4*fileBase d*(x.length+2)^46
  steps : work d x ≤ (timeBase d + atlasBase)*(x.length+2)^44
  lookup : AtlasOK (parse x).2
  arithmetic : intermediate d (parse x).2
  bits : width d x ≤ widthBase d*(x.length+2)^44

theorem forward {d : Constants} (r : Ready d) (x : Word) : Forward d x := by
  obtain ⟨p,e,h,b⟩ := lower_ok r.correct x
  obtain ⟨u,a⟩ := atlas_ok (parse x).2
  have z := input_length x
  have y : (inputLength (parse x).2)^6 ≤ (x.length+2)^44 :=
    (Nat.pow_le_pow_left z 6).trans (Nat.pow_le_pow_right (by omega) (by decide))
  refine ⟨p,e,b,?_,u,r.widths_ok _,?_⟩
  · rw [add_mul]
    exact Nat.add_le_add h (a.trans (Nat.mul_le_mul_left _ y))
  · exact (uniform_width d (s:=inputLength (parse x).2) (Nat.succ_pos _)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left z _))

theorem both_directions :
    (∃ d, ∀ x, Forward d x) ∧
    (∀ x, valid x → (unfolds x ↔ sat (upper x)) ∧
      (surface x).work ≤ Table.upperSteps 1*x.length^4 ∧
      (upper x).length ≤ 9*(Table.upperLength 1)^2*x.length^10) := by
  obtain ⟨d,r⟩ := ready
  exact ⟨⟨d,forward r⟩,fun _ p => upper_ok p⟩

end VertexDecision.Binary

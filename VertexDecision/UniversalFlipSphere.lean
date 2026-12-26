import VertexDecision.UniversalWideInteger
import VertexDecision.UniversalFlipSpace

noncomputable section
namespace VertexDecision.Universal.Fabric.Wide
open Decor
open Flare Trace.Build Ten.World Tilt
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option Elab.async false

open Cap.Pins FrameRecover Variants Printer
open Bloom.Search.Binary.Gen Complexity

local instance selectInhab (x : Word) : Nonempty (Fin (supply x).n) :=
  ⟨(Printer.reaches x).choose⟩

local instance selectInhabPlates (x : Word) : Nonempty (Plates x) :=
  ⟨.inl (Printer.reaches x).choose⟩

open VertexDecision.Array (Equation)

theorem orders (x : Word) (b : Plates x → Bool)
    {P : (assembly x).pins.Ancestry} {C : (assembly x).Flag → P2} {w : Plates x → ℝ}
    (fit : (assembly x).Scaled (real2 ∘ C)) (good : Prototype P C w) :
    ∃ (S : Instance) (e : Plates x ↪ S.F), S.plated 12 ∧
      Fintype.card S.F + Fintype.card S.N + 6141 ≤
        211212 * ((supply x).n * (2 * (supply x).height + 7)) ∧
      S.preserves e ∧ (S.selection e ↔ ∃ f, (assembly x).Placed f) ∧
      (S.unfolds → ∃ v, (Binary.parse x).2.eval v) ∧
      (((∃ v, (Binary.parse x).2.eval v) → Initial S) →
        ∀ policy, OrdinaryPolicy.Models S policy (∃ v, (Binary.parse x).2.eval v)) := by
  let A := (assembly x).pins
  obtain ⟨_,_,up,metric⟩ := (A.reprint_prototype b good).space
  have small : ∀ i, Flags.mass ((A.reorient b).plates.uses i) ≤ 12 :=
    fun i => ((assembly x).sides i).trans (Wide.small x i)
  obtain ⟨S,e,valid,count,read,keep⟩ := up.selected metric small
  have part := read.trans ((A.reprint_paper b C).trans ((assembly x).print_iff fit))
  have neg (u : S.unfolds) : ∃ v, (Binary.parse x).2.eval v := by
    obtain ⟨d,y⟩ := u
    obtain ⟨f,h,_⟩ := keep d y
    obtain ⟨g,k⟩ := part.mp ⟨f,h⟩
    exact Wide.sound x k
  refine ⟨S,e,valid,?_,keep,part,neg,?_⟩
  · rw [count]
    exact (Nat.mul_le_mul_left 17601 (total x (data x) (recipe x).bound)).trans (by rw [← Nat.mul_assoc])
  intro init policy
  refine ⟨OrdinaryPolicy.has_frame valid.1,?_⟩
  intro G f faith
  exact ⟨fun u => (init u).all valid.1 policy faith,fun ⟨z,a,_⟩ => neg ⟨z,a⟩⟩

end VertexDecision.Universal.Fabric.Wide

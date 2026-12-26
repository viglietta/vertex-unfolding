import VertexDecision.PipelineCost

noncomputable section
namespace VertexDecision.Binary
open Trace.Build
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 220000
set_option Elab.async false

structure Bounds (d : Constants) (x : Word) (out : Word × ℕ) : Prop where
  promise : restricted out.1
  answer : sat x ↔ unfolds out.1
  complexity : (surface out.1).rows.length + (surface out.1).coordinates.length ≤
    countBase*(x.length+2)^2
  coordinates : (surface out.1).Describes (sat x) (bitsBase d*(x.length+2)^44)
  length : out.1.length ≤ 4*fileBase d*(x.length+2)^46
  operations : out.2 ≤ forwardBase d*(x.length+2)^46
  intermediateWidths : intermediate d (parse x).2 ∧ shifted d (parse x).2
  widthBound : width d x ≤ widthBase d*(x.length+2)^44

theorem bounds {a : Atlas.Data} (h : a.Agrees) {d : Constants} (r : Ready d)
    (x : Word) : Bounds d x (translate h d x) := by
  have k := forward r x
  have e := translate_eq h d x
  refine ⟨e.symm ▸ k.promise,e.symm ▸ k.equivalent,?_,?_,?_,translate_steps h d x r,
    ⟨k.arithmetic,r.shifted_ok _⟩,k.bits⟩
  · rw [e,lower,surface_ok]
    exact (r.correct (parse x).2).2.2.1.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (input_length x) _))
  · rw [e,lower,surface_ok,sat_iff]
    exact (r.correct (parse x).2).2.2.2.1.weaken
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (input_length x) _))
  · rw [e]
    exact k.size

theorem decision :
    (∃ (a : Atlas.Data) (h : a.Agrees) (d : Constants), ∀ x, Bounds d x (translate h d x)) ∧
    (∀ y, valid y → (unfolds y ↔ sat (upper y)) ∧
      (upper y).length ≤ 9*(Table.upperLength 1)^2*y.length^10 ∧
      reverseWork y ≤ reverseBase*(y.length+2)^10) := by
  obtain ⟨d,r⟩ := ready
  exact ⟨⟨Atlas.full,Atlas.full_agrees,d,bounds Atlas.full_agrees r⟩,
    fun _ v => ⟨(upper_ok v).1,(upper_ok v).2.2,reverse_bound v⟩⟩

end VertexDecision.Binary

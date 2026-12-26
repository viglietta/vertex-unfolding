import VertexDecision.Annulus

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Slice

variable {V T P : Type} {L : Outline V T P} {low : V → V2} {h : Side T → V2}
variable (good : L.RingPlan low h) (s : Side T)

local notation "Y" => lay low h

namespace RingPlan
include good

theorem arms : Meet Y (L.arm s) (L.arm (turn s)) := by
  unfold arm
  rw [twice]
  refine Slice.across (a := highAtom V s) (b := L.footAtom (turn s)) ?_ (finish _ _).le (start _ _).le
    (.inr ⟨finish _ _,by simp⟩) (.inl (good.inner s).2.1.1) (.inl ?_)
  · rw [Slice.reverse]
    exact neg_nonpos.mpr (good.inner s).1.1.le
  · rw [Cell.rotate]
    simpa only [prev_turn] using! good.sector (turn s)

theorem front : Meet Y (L.arm s) (L.wedge s) := by
  refine Slice.across (a := L.footAtom s) (b := highAtom V s) (start _ _).le ?_ (finish _ _).le
    (.inr ⟨start _ _,by simp⟩) (.inr ⟨finish _ _,by simp⟩) (.inl (good.sector s))
  rw [Slice.reverse,Cell.rotate,Cell.rotate]
  exact neg_nonpos.mpr (good.inner s).1.1.le

theorem back : Meet Y (L.arm s) (L.wedge (turn s)) := by
  unfold wedge
  rw [prev_turn]
  refine Slice.across (a := highAtom V s) (b := L.footAtom (turn s)) ?_ (finish _ _).le (start _ _).le
    (.inr ⟨finish _ _,by simp⟩) (.inl ?_) (.inr ⟨start _ _,by simp⟩)
  · rw [Slice.reverse]
    exact neg_nonpos.mpr (good.inner s).1.1.le
  · rw [Cell.rotate]
    simpa only [prev_turn] using! good.sector (turn s)

theorem other : Meet Y (L.arm s) (L.wedge (prev s)) := by
  unfold wedge
  rw [twiceBack]
  refine Slice.across (a := L.footAtom s) (b := highAtom V s) (start _ _).le ?_ (finish _ _).le
    (.inl ?_) (.inl (good.sector s)) (.inl (good.away s))
  · rw [Slice.reverse,Cell.rotate,Cell.rotate]
    exact neg_nonpos.mpr (good.inner s).1.1.le
  · rw [Cell.rotate]
    exact (good.inner s).2.2.1

theorem toEye : Meet Y (L.arm s) (eye V s) := by
  refine Slice.across (a := L.footAtom s) (b := highAtom V s) (start _ _).le ?_ (finish _ _).le
    (.inr ⟨finish _ _,by simp⟩) (.inl (good.away s)) (.inl (good.sector s))
  rw [Slice.reverse,Cell.rotate,Cell.rotate]
  exact neg_nonpos.mpr (good.inner s).1.1.le

theorem wedges : Meet Y (L.wedge s) (L.wedge (turn s)) := by
  unfold wedge
  rw [prev_turn]
  refine Slice.across (a := highAtom V (prev s)) (b := highAtom V s) ?_ (finish _ _).le (start _ _).le
    (.inl ?_) (.inl ?_) (.inr ⟨finish _ _,by simp⟩)
  · rw [Slice.reverse,Cell.rotate]
    exact neg_nonpos.mpr (good.sector s).le
  · rw [Cell.rotate,Cell.rotate]
    simpa only [twiceBack,turn_prev] using! good.endpos (prev s)
  · rw [Cell.rotate]
    exact good.inside s

theorem inner_edge : Meet Y (L.wedge s) (eye V s) := by
  refine Slice.across (a := highAtom V (prev s)) (b := highAtom V s) ?_ (finish _ _).le (start _ _).le
    (.inr ⟨finish _ _,by simp⟩) (.inl ?_) (.inr ⟨start _ _,by simp⟩)
  · rw [Slice.reverse,Cell.rotate]
    exact neg_nonpos.mpr (good.sector s).le
  · rw [Cell.rotate]
    exact good.inside s

end RingPlan

theorem sideTrio {s j : Side T} (e : s.2 = j.2) : j = s ∨ j = turn s ∨ j = prev s := by
  rcases (by decide : ∀ i k : Fin 3, k = i ∨ k = i+1 ∨ k = i+2) s.1 j.1 with q|q|q
  · exact .inl (Prod.ext q e.symm)
  · exact .inr (.inl (Prod.ext q e.symm))
  · exact .inr (.inr (Prod.ext q e.symm))

theorem same_eye {s j : Side T} (e : s.2 = j.2) : eye V s = eye V j := by
  rcases sideTrio e with rfl|rfl|rfl
  · rfl
  · ext
    simp only [eye,twice,prev_turn,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · ext
    simp only [eye,twiceBack,turn_prev,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto

def arc (L : Outline V T P) (s : Side T) : Fin 3 → Set (Atom V T)
  | 0 => L.arm s
  | 1 => L.wedge s
  | 2 => eye V s

namespace RingPlan
include good

theorem local_pair {j : Side T} (same : s.2 = j.2) (p q : Fin 3) :
    Meet Y (L.arc s p) (L.arc j q) := by
  have keys : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases keys p with rfl|rfl|rfl <;> rcases keys q with rfl|rfl|rfl <;> simp only [arc]
  · rcases sideTrio same with rfl|rfl|rfl
    · exact Meet.refl _ _
    · exact good.arms s
    · simpa only [turn_prev] using (good.arms (prev s)).symm
  · rcases sideTrio same with rfl|rfl|rfl
    · exact good.front _
    · exact good.back _
    · exact good.other _
  · rw [← same_eye same]
    exact good.toEye _
  · rcases sideTrio same.symm with rfl|rfl|rfl
    · exact (good.front _).symm
    · exact (good.back _).symm
    · exact (good.other _).symm
  · rcases sideTrio same with rfl|rfl|rfl
    · exact Meet.refl _ _
    · exact good.wedges s
    · simpa only [turn_prev] using (good.wedges (prev s)).symm
  · rw [← same_eye same]
    exact good.inner_edge _
  · rw [same_eye same]
    exact (good.toEye _).symm
  · rw [same_eye same]
    exact (good.inner_edge _).symm
  · rw [same_eye same]
    exact Meet.refl _ _

end RingPlan
end VertexDecision.Cap.Outline

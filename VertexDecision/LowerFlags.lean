import VertexDecision.LabelWalls
import VertexDecision.FlagCount

noncomputable section
namespace VertexDecision.Cap.Plates
open scoped Classical
open Walls

variable {U K B R : Type} (A : Plates U K B R)
variable [Fintype R] [Fintype B] [Fintype U]

theorem plate_flags : Flags.size A.uses = Fintype.card R := by
  apply Flags.model _ (fun x => (A.owner x,A.point x))
  · exact fun x y h => A.unique _ _ (Prod.mk.inj h).1 (Prod.mk.inj h).2
  · rintro ⟨u,b⟩
    exact ⟨fun ⟨x,h,g⟩ => ⟨x,Prod.ext h g⟩,
      fun ⟨x,e⟩ => ⟨x,(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩⟩

omit [Fintype U] in
theorem bottom_flags :
    Flags.size (feet A.march A.ground) =
      Fintype.card (Belt R) + Fintype.card R := by
  let first (w : Belt R) (b : B) := b = A.ground w
  let extra (w : Belt R) (b : B) := side A.march A.ground w ∧ b = A.ground (A.march w)
  have all : feet A.march A.ground = fun w b => first w b ∨ extra w b := by
    funext w b
    apply propext
    unfold feet first extra side
    grind
  rw [all,Flags.disjoint]
  · congr 1
    · apply Flags.model _ (fun w => (w,A.ground w))
      · exact fun _ _ h => (Prod.mk.inj h).1
      · rintro ⟨w,b⟩
        exact ⟨fun h => ⟨w,Prod.ext rfl h.symm⟩,fun ⟨v,h⟩ => by
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          rfl⟩
    · apply Flags.model _ (fun x => ((x,0),A.ground (A.march (x,0))))
      · exact fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).1
      · rintro ⟨⟨x,i⟩,b⟩
        change extra (x,i) b ↔ _
        constructor
        · rintro ⟨h,rfl⟩
          have e : i = 0 := (A.phase _).mp h
          subst i
          exact ⟨x,rfl⟩
        · rintro ⟨y,e⟩
          obtain ⟨k,rfl⟩ := Prod.mk.inj e
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
          exact ⟨(A.phase _).mpr rfl,rfl⟩
  · exact fun _ _ h g => g.1 (h.symm.trans g.2)

variable {V T : Type} (L : Outline V T A.Label) (agree : ∀ w, L.succ w = A.walk w)

omit [Fintype U] in
theorem feet_count :
    Flags.size (feet L.perm (A.bands L agree).floor) =
      Fintype.card (Option A.Label) + Fintype.card R := by
  have e : feet L.perm (A.bands L agree).floor = feet A.march A.ground ∘ A.mark := by
    funext w b
    change (b = A.ground (A.mark w) ∨ b = A.ground (A.mark (L.succ w))) = _
    rw [agree,A.marked]
    rfl
  rw [e,Flags.reindex,A.bottom_flags,Fintype.card_congr A.mark]

end VertexDecision.Cap.Plates

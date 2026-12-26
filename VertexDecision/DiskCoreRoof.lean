import VertexDecision.DiskLowBound
import VertexDecision.DiskSocket

noncomputable section
namespace VertexDecision.Cap.Outline
open Patch
open scoped Classical
set_option synthInstance.maxSize 8192

variable {U V T P B : Type} {r : T} (L : Outline V T P) (special : P)
    (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool) (chart : Chart P sel)

theorem roof_exception (i : Fin 3) (d : UnitDisk P sel) :
    let x : Vertex V P sel := .inr (i,d)
    ((∃ p, corner (.inr (hub (L.wall (some p)))) = x) ∧
      Few (fun f => L.holds special sel order f x) 17 ∧
      (∀ w, ¬L.top special sel w (.inl x))) ∨
      Few (fun f => L.holds special sel order f x) 12 := by
  have fresh (k : Row) (c : Ordinary P sel) :
      Few (fun f => L.holds special sel order f (.inr (i,Patch.tag k c))) 12 := by
    apply (L.few_at_source special sel order (.inr (i,Patch.tag k c)) c.val).weaken (by decide)
      |>.of_imp
    exact fun _ h => ⟨h,L.only_cell special sel order h⟩
  rcases d with (k|c|c|c)|c|c
  · rcases L.hub_count special (i,k) with ⟨p,e,_⟩|g
    · rcases L.old_high special sel order (i,k) with h|h
      · exact .inl ⟨⟨p,by rw [e]; rfl⟩,h⟩
      exact .inr h
    exact .inr (g.fiber (source sel) (fun _ h => L.project special sel order h)
      (L.few_at_source special sel order _))
  · exact .inr (fresh 0 c)
  · exact .inr (fresh 1 c)
  · exact .inr (fresh 2 c)
  · exact .inr (fresh 3 c)
  exact .inr (fresh 4 c)

variable [Fintype P] [Fintype T] (C : Walls.Base L.perm B U)
    (count : Fintype.card T + 2 = Fintype.card (Option P))

local notation "D" => L.deck special sel order chart count C
local notation "Use" => L.shellUses special sel order chart C count

theorem core_upper {k b : ℕ} (x : Vertex V P sel)
    (roof : Few (fun f => L.holds special sel order f x) k)
    (wall : Few (fun w => L.top special sel w (.inl x)) b) :
    Few (fun f => Use (.inl f) (.inl (.inl x))) (k+b) := by
  let keep (g : SurfaceF U P sel) :=
    Walls.uses D C g (.inl (.inl x)) ∧ ∀ d p, g ≠ .inl (.inr (d,p))
  have q : Few keep (k+0+(0+b)) := by
    apply Few.split (n:=k+0) (m:=0+b)
    · apply Few.split
      · exact roof.of_imp (fun _ g => g.1)
      exact Few.none (fun y e => e.2 y.1 y.2 rfl)
    exact Few.split (Few.none (fun _ e => e.1)) (wall.of_imp (fun _ e => e.1))
  rw [Nat.zero_add] at q
  exact q.inject (fun f => (shellEquiv special sel).symm (.inl f))
    (fun f g => ⟨g,old_index special sel f⟩)
    (fun _ _ _ _ e => Sum.inl.inj ((shellEquiv special sel).symm.injective e))

theorem core_high (i : Fin 3) (d : UnitDisk P sel) :
    let x : Vertex V P sel := .inr (i,d)
    ((∃ p, corner (.inr (hub (L.wall (some p)))) = x) ∧
        Few (fun f => Use (.inl f) (.inl (.inl x))) 17) ∨
      Few (fun f => Use (.inl f) (.inl (.inl x))) 14 := by
  rcases L.roof_exception special sel order i d with ⟨h,r,w⟩|r
  · exact .inl ⟨h,L.core_upper special sel order chart C count _ r (Few.none w)⟩
  exact .inr (L.core_upper special sel order chart C count _ r ((D).top_bound _))

end VertexDecision.Cap.Outline

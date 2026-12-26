import VertexDecision.DiskShortClosedLocal

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare Relation
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)

local notation "E26" => L.shortEdge special sel order chart C count g
local notation "U26" => L.shortUses special sel order chart C count g
local notation "Core" => L.coreEdge special sel order C count
local notation "Point" => shortPoint (V:=V) (B:=B) sel chart
local notation "Pt" => ShortV V P B sel
local notation "Old" => L.shellUses special sel order (standard sel) C count
local notation "OldE" => L.shellEdge special sel order (standard sel) C count

theorem short_closed_core (x y : CoreV V P B sel) (e : Core x y) :
    ExactlyTwo (fun f => U26 f (.inl x) ∧ U26 f (.inl y)) := by
  by_cases h : ∃ d i j, x = socket sel d i ∧ y = socket sel d j
  · obtain ⟨d,i,j,rfl,rfl⟩ := h
    have n : i ≠ j := by
      rintro rfl
      exact Walls.simple (L.deck special sel order (standard sel) count C) C
        (original sel (socket sel d i)) e
    have k := L.short_closed_border special sel order chart C count g d _ _
      ((chart d).symm.injective.ne n)
    simpa only [shortPoint,Equiv.apply_symm_apply] using k
  have undo (d : UnitDisk P sel) (z : CoreV V P B sel) (i : DiskMap.Pt)
      (eq : onDisk sel (standard sel) d i = original sel z) :
      ∃ j, z = socket sel d j := by
    rcases i with i|i
    · exact ⟨i,(original_inj sel eq.symm)⟩
    cases z <;> cases eq
  let hit (f : IndexF U P sel) := Old f (original sel x) ∧ Old f (original sel y)
  have pull (f : IndexF U P sel) (a : hit f) : ∃ t, f = .inl t := by
    rcases f with t|⟨d,p⟩
    · exact ⟨t,rfl⟩
    obtain ⟨i,_,u⟩ := (L.shell_added special sel order (standard sel) C count d p _).mp a.1
    obtain ⟨j,_,v⟩ := (L.shell_added special sel order (standard sel) C count d p _).mp a.2
    obtain ⟨i,b⟩ := undo d x i u
    obtain ⟨j,c⟩ := undo d y j v
    exact (h ⟨d,i,j,b,c⟩).elim
  obtain ⟨a,b,ne,rule⟩ := L.shell_closed special sel order (standard sel) C count _ _ e
  obtain ⟨s,rfl⟩ := pull a ((rule a).mpr (.inl rfl))
  obtain ⟨t,rfl⟩ := pull b ((rule b).mpr (.inr rfl))
  refine ⟨.inl s,.inl t,fun z => ne (congrArg Sum.inl (Sum.inl.inj z)),?_⟩
  rintro (f|⟨d,p⟩)
  · exact (rule (.inl f)).trans (by simp)
  refine ⟨?_,by rintro (q|q) <;> cases q⟩
  rintro ⟨⟨i,_,u⟩,⟨j,_,v⟩⟩
  rcases i with i|i <;> rcases j with j|j <;> try contradiction
  exact (h ⟨d,chart d i,chart d j,(Sum.inl.inj u).symm,(Sum.inl.inj v).symm⟩).elim

theorem short_closed (x y : Pt) (e : E26 x y) :
    ExactlyTwo (fun f => U26 f x ∧ U26 f y) := by
  rcases e with ⟨a,b,h,rfl,rfl⟩|⟨d,i,j,h,rfl,rfl⟩
  · exact L.short_closed_core special sel order chart C count g a b h
  exact L.short_closed_panel special sel order chart C count g d i j h

end VertexDecision.Cap.Outline

import VertexDecision.DiskShortAdj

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

theorem short_pair_at (d e : UnitDisk P sel) (i j : ShortBand.Pt) (f : ShortBand.Panel) :
    (U26 (.inr (e,f)) (Point d i) ∧ U26 (.inr (e,f)) (Point d j)) ↔
    e = d ∧ ShortBand.touches (g d) i j f := by
  constructor
  · rintro ⟨⟨a,p,h⟩,⟨b,q,k⟩⟩
    obtain ⟨rfl,rfl⟩ := shortPoint_inj sel chart h
    obtain ⟨_,rfl⟩ := shortPoint_inj sel chart k
    exact ⟨rfl,p,q⟩
  rintro ⟨rfl,p,q⟩
  exact ⟨⟨_,p,rfl⟩,⟨_,q,rfl⟩⟩

theorem short_closed_border (d : UnitDisk P sel) (i j : Fin 3) (ne : i ≠ j) :
    ExactlyTwo (fun f => U26 f (Point d (.inl i)) ∧ U26 f (Point d (.inl j))) := by
  obtain ⟨f,a,u⟩ := L.core_border special sel order C count d _ _ ((chart d).injective.ne ne)
  obtain ⟨p,b,v⟩ := ShortBand.rim_count (g d) ne
  refine ⟨.inl f,.inr (d,p),by simp,?_⟩
  rintro (k|⟨e,t⟩)
  · exact ⟨fun h => .inl (congrArg Sum.inl (u _ h)),by rintro (h|h) <;> cases h; exact a⟩
  dsimp only
  rw [L.short_pair_at]
  constructor
  · exact fun h => .inr (congrArg Sum.inr (Prod.ext h.1 (v _ h.2)))
  rintro (h|h) <;> cases h
  exact ⟨rfl,b⟩

theorem short_closed_interior (d : UnitDisk P sel) (i j : ShortBand.Pt)
    (empty : ∀ f, U26 (.inl f) (Point d i) ∧ U26 (.inl f) (Point d j) → False)
    (h : ExactlyTwo (ShortBand.touches (g d) i j)) :
    ExactlyTwo (fun f => U26 f (Point d i) ∧ U26 f (Point d j)) := by
  obtain ⟨p,q,ne,rule⟩ := h
  refine ⟨.inr (d,p),.inr (d,q),fun e => ne (Prod.mk.inj (Sum.inr.inj e)).2,?_⟩
  rintro (f|⟨e,t⟩)
  · exact ⟨fun h => (empty f h).elim,by rintro (h|h) <;> cases h⟩
  dsimp only
  rw [L.short_pair_at,rule]
  simp only [Sum.inr.injEq,Prod.mk.injEq,and_or_left]

theorem short_closed_panel (d : UnitDisk P sel) (i j : ShortBand.Pt)
    (e : ShortBand.edge (g d) i j) :
    ExactlyTwo (fun f => U26 f (Point d i) ∧ U26 f (Point d j)) := by
  have dir {a b : ShortBand.Pt} (h : ShortBand.Arc (g d) a b) :
      ExactlyTwo (fun f => U26 f (Point d a) ∧ U26 f (Point d b)) := by
    cases h with
    | boundary i j n => exact L.short_closed_border special sel order chart C count g d i j n
    | spoke i =>
      exact L.short_closed_interior special sel order chart C count g d _ _
        (fun _ h => h.2) (ShortBand.spoke_count (g d) i)
    | peak i =>
      exact L.short_closed_interior special sel order chart C count g d _ _
        (fun _ h => h.2) (ShortBand.peak_count (g d) i)
    | ledge i =>
      exact L.short_closed_interior special sel order chart C count g d _ _
        (fun _ h => h.2) (ShortBand.ledge_count (g d) i)
  rcases e with h|h
  · exact dir h
  simpa only [and_comm] using dir h

end VertexDecision.Cap.Outline

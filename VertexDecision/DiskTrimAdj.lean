import VertexDecision.DiskTrimEdge

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)

local notation "E26" => L.trimEdge special sel order chart C count g
local notation "U26" => L.trimUses special sel order chart C count g

theorem trim_edge_core (x y : CoreV V P B sel) :
    E26 (.inl x) (.inl y) ↔ L.coreEdge special sel order C count x y := by
  refine ⟨?_,fun h => .inl ⟨_,_,h,rfl,rfl⟩⟩
  rintro (⟨a,b,e,h,k⟩|⟨d,i,j,e,h,k⟩)
  · cases h; cases k; exact e
  cases i with
  | inr _ => contradiction
  | inl i =>
    cases j with
    | inr _ => contradiction
    | inl j =>
      have ne : i ≠ j := by
        rintro rfl
        rcases e with e|e <;> cases e <;> contradiction
      cases h; cases k
      exact .inr ⟨d,DiskMap.base (chart d i),DiskMap.base (chart d j),
        .inl (.boundary _ _ ((chart d).injective.ne ne)),rfl,rfl⟩

theorem trim_simple (x : TrimV V P B sel) : ¬E26 x x := by
  rintro (⟨a,b,e,rfl,k⟩|⟨d,i,j,e,rfl,k⟩)
  · obtain rfl := Sum.inl.inj k
    exact Walls.simple (L.deck special sel order (standard sel) count C) C _ e
  have eq := (trimPoint_inj sel chart k).2
  have diff {u v : Trim.Pt} (w : Trim.Arc (g d) u v) : u ≠ v := by
    cases w with
    | boundary a b n => exact fun e => n (Sum.inl.inj e)
    | ledge i => exact fun e => Trim.next_ne _ (Option.some.inj (Sum.inr.inj e.symm))
    | spoke _ => intro e; cases e
    | peak _ => intro e; cases e
  exact e.elim (fun u => diff u eq.symm) (fun u => diff u eq)

theorem trim_edge_local (d : UnitDisk P sel) (x y : Trim.Pt) :
    E26 (trimPoint sel chart d x) (trimPoint sel chart d y) ↔ Trim.edge (g d) x y := by
  refine ⟨fun h => ?_,fun h => .inr ⟨d,x,y,h,rfl,rfl⟩⟩
  have ne : x ≠ y := by
    rintro rfl
    exact L.trim_simple special sel order chart C count g _ h
  rcases h with ⟨_,_,_,f,k⟩|⟨e,i,j,a,f,k⟩
  · cases x <;> cases y <;> try contradiction
    exact .inl (.boundary _ _ (fun t => ne (congrArg Sum.inl t)))
  obtain ⟨rfl,rfl⟩ := trimPoint_inj sel chart f
  obtain ⟨_,rfl⟩ := trimPoint_inj sel chart k
  exact a

end VertexDecision.Cap.Outline

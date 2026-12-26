import VertexDecision.DiskShortAdj
import VertexDecision.WallShared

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

local notation "E26" => L.shortEdge special sel order chart C count g
local notation "U26" => L.shortUses special sel order chart C count g

theorem short_both (x y : ShortV V P B sel) (e : E26 x y) : E26 y x := by
  rcases e with ⟨u,v,a,rfl,rfl⟩|⟨d,i,j,a,rfl,rfl⟩
  · exact .inl ⟨v,u,Walls.both (L.deck special sel order (standard sel) count C) C _ _ a,rfl,rfl⟩
  exact .inr ⟨d,j,i,a.symm,rfl,rfl⟩

theorem short_mixed (f : CoreF U P sel) (d : UnitDisk P sel) (k : ShortBand.Panel)
    (x y : ShortV V P B sel) (n : x ≠ y)
    (a : U26 (.inl f) x) (b : U26 (.inl f) y)
    (s : U26 (.inr (d,k)) x) (t : U26 (.inr (d,k)) y) :
    E26 x y ∧ ∀ z, U26 (.inl f) z → U26 (.inr (d,k)) z → z = x ∨ z = y := by
  obtain ⟨i|i,m,rfl⟩ := s
  case inr => contradiction
  obtain ⟨j|j,r,rfl⟩ := t
  case inr => contradiction
  have ne : i ≠ j := by rintro rfl; contradiction
  refine ⟨.inr ⟨d,_,_,.inl (.boundary i j ne),rfl,rfl⟩,?_⟩
  rintro _ u ⟨h|h,z,rfl⟩
  · have hit : h = i ∨ h = j := by
      have p := m.2
      have q := r.2
      have w := z.2
      unfold ShortBand.sees at p q w
      grind
    rcases hit with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  contradiction

theorem short_shared : Clean U26 E26 := by
  rintro (f|⟨d,f⟩) (k|⟨e,k⟩) x y n v a b s t
  · rcases x with x|x <;> rcases y with y|y <;> try contradiction
    let F := (shellEquiv (U:=U) special sel).symm
    have neq : F (.inl f) ≠ F (.inl k) := fun h => n (congrArg Sum.inl (Sum.inl.inj (F.injective h)))
    have diff : x ≠ y := fun h => v (congrArg Sum.inl h)
    obtain ⟨w,h⟩ := L.full_shared special sel order (standard sel) C count
      _ _ _ _ neq ((original_inj sel).ne diff) a b s t
    refine ⟨.inl ⟨x,y,w,rfl,rfl⟩,?_⟩
    rintro (z|z) u q
    · exact (h (original sel z) u q).imp (fun i => congrArg Sum.inl (original_inj sel i))
        (fun i => congrArg Sum.inl (original_inj sel i))
    contradiction
  · exact L.short_mixed special sel order chart C count g f e k x y v a b s t
  · obtain ⟨w,h⟩ := L.short_mixed special sel order chart C count g k d f x y v s t a b
    exact ⟨w,fun _ u q => h _ q u⟩
  obtain ⟨i,l,rfl⟩ := a
  obtain ⟨j,r,rfl⟩ := b
  obtain ⟨z,sz,eq⟩ := s
  obtain ⟨rfl,rfl⟩ := shortPoint_inj sel chart eq
  have t' := (L.short_at special sel order chart C count g _ _ _).mp t
  obtain ⟨w,h⟩ := ShortBand.shared _ _ _ _ _
    (fun eq => n (by rw [eq])) (fun eq => v (by rw [eq])) l r sz t'
  refine ⟨.inr ⟨_,_,_,w,rfl,rfl⟩,?_⟩
  rintro _ ⟨j',a,rfl⟩ b
  exact (h _ a ((L.short_at special sel order chart C count g _ _ _).mp b)).imp
    (fun e => by rw [e]) (fun e => by rw [e])

end VertexDecision.Cap.Outline

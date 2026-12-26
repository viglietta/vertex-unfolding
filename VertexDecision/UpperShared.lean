import VertexDecision.RoofShared
import VertexDecision.DiskShared

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Relation Patch
open scoped Classical

variable {V T P : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)

private theorem stock {a b c i j : Fin 3}
    (ne : a ≠ b) (s : i = a ∨ j = a) (t : i = b ∨ j = b) (u : i = c ∨ j = c) :
    c = a ∨ c = b := by grind

theorem at_most_two {g : DiskMap.Panel} {a b c : Fin 3} (ne : a ≠ b)
    (u : DiskMap.has g (.inl a)) (v : DiskMap.has g (.inl b))
    (w : DiskMap.has g (.inl c)) : c = a ∨ c = b :=
  stock ne u.2 v.2 w.2

theorem core_of_panel {f : Piece P sel} {d : UnitDisk P sel} {g : DiskMap.Panel}
    {x : UpperV V P sel}
    (a : L.allUses special sel order chart (.inl f) x)
    (b : L.allUses special sel order chart (.inr (d,g)) x) :
    ∃ i, DiskMap.has g (.inl i) ∧ x = .inl (mount sel chart d i) := by
  obtain ⟨i|i,h,rfl⟩ := b
  · exact ⟨i,h,rfl⟩
  · exact False.elim a

theorem mixed {f : Piece P sel} {d : UnitDisk P sel} {g : DiskMap.Panel}
    {x y : UpperV V P sel} (xy : x ≠ y)
    (a : L.allUses special sel order chart (.inl f) x)
    (b : L.allUses special sel order chart (.inl f) y)
    (p : L.allUses special sel order chart (.inr (d,g)) x)
    (q : L.allUses special sel order chart (.inr (d,g)) y) :
    L.allEdges special sel order chart x y ∧
      ∀ z, L.allUses special sel order chart (.inl f) z →
        L.allUses special sel order chart (.inr (d,g)) z → z = x ∨ z = y := by
  obtain ⟨i,hi,rfl⟩ := L.core_of_panel special sel order chart a p
  obtain ⟨j,hj,rfl⟩ := L.core_of_panel special sel order chart b q
  have ne : i ≠ j := fun h => xy (by rw [h])
  refine ⟨.inr ⟨d,_,_,.inl (.boundary i j ne),rfl,rfl⟩,?_⟩
  intro z m n
  obtain ⟨k,hk,rfl⟩ := L.core_of_panel special sel order chart m n
  rcases at_most_two ne hi hj hk with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

theorem upper_clean : Clean (L.allUses special sel order chart) (L.allEdges special sel order chart) := by
  rintro (f|⟨d,g⟩) (f'|⟨d',g'⟩) x y ne xy a b c e
  · cases x with
    | inr _ => exact False.elim a
    | inl x =>
      cases y with
      | inr _ => exact False.elim b
      | inl y =>
        obtain ⟨adj,only⟩ := L.mesh_clean special sel order f f' x y
          (fun h => ne (congrArg Sum.inl h)) (fun h => xy (congrArg Sum.inl h)) a b c e
        refine ⟨.inl ⟨_,_,adj,rfl,rfl⟩,?_⟩
        rintro (z|z) q t
        · exact (only z q t).imp (congrArg Sum.inl) (congrArg Sum.inl)
        · exact False.elim q
  · exact L.mixed special sel order chart xy a b c e
  · obtain ⟨adj,only⟩ := L.mixed special sel order chart xy c e a b
    exact ⟨adj,fun z p q => only z q p⟩
  · obtain ⟨u,hu,rfl⟩ := a
    obtain ⟨v,hv,rfl⟩ := b
    obtain ⟨rfl,hg⟩ := Glue.from_disk _ (mount_disjoint sel chart)
      (d := d) (u := u) (v := v) (e := d') (f := g') (inc := L.holds special sel order) ⟨c,e⟩
    obtain ⟨adj,only⟩ := DiskMap.shared g g' u v (fun h => ne (by rw [h]))
      (fun h => xy (congrArg _ h)) hu hv hg.1 hg.2
    refine ⟨.inr ⟨_,_,_,adj,rfl,rfl⟩,?_⟩
    rintro z ⟨p,hp,rfl⟩ q
    have hz := (Glue.placed_same _ (L.holds special sel order)
      (mount_disjoint sel chart) _ _ _).mp q
    rcases only p hp hz with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl

theorem upper_two {f : UpperF P sel} {w : Option P} {x y z : UpperV V P sel}
    (ne : x ≠ y)
    (a : L.allUses special sel order chart f x) (b : L.allUses special sel order chart f y)
    (c : L.allUses special sel order chart f z)
    (p : L.top special sel w x) (q : L.top special sel w y) (s : L.top special sel w z) :
    z = x ∨ z = y := by
  obtain ⟨u,hu,rfl⟩ := L.top_outer special sel p
  obtain ⟨v,hv,rfl⟩ := L.top_outer special sel q
  obtain ⟨t,ht,rfl⟩ := L.top_outer special sel s
  rcases f with i|⟨d,g⟩
  · have xy : u ≠ v := fun h => ne (congrArg (retain sel) h)
    have out := L.two_outer special (i := source sel i)
      (L.project special sel order a) (L.project special sel order b)
      (L.project special sel order c) xy hu hv ht
    exact out.imp (congrArg (retain sel)) (congrArg (retain sel))
  · obtain ⟨i|i,hi,ei⟩ := a
    · obtain ⟨j|j,hj,ej⟩ := b
      · obtain ⟨k|k,hk,ek⟩ := c
        · have ij : i ≠ j := fun h => ne (ei.symm.trans (h.symm ▸ ej))
          rcases at_most_two ij hi hj hk with rfl|rfl
          · exact .inl (ek.symm.trans ei)
          · exact .inr (ek.symm.trans ej)
        · cases ek
      · cases ej
    · cases ei

end VertexDecision.Cap.Outline

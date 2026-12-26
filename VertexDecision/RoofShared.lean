import VertexDecision.Outer

noncomputable section
namespace VertexDecision.Cap
open Flare Relation Patch

variable {V T P : Type} {r : T}

def Clean {A B : Type} (u : A → B → Prop) (a : B → B → Prop) :=
  ∀ f g x y, f ≠ g → x ≠ y → u f x → u f y → u g x → u g y →
    a x y ∧ ∀ z, u f z → u g z → z = x ∨ z = y

theorem Triangle.cover {τ : Triangle V T P} {x y z : Corner V T P}
    (p : τ.has x) (q : τ.has y) (r : τ.has z)
    (a : x ≠ y) (b : z ≠ x) (c : z ≠ y) (u : Corner V T P) (h : τ.has u) :
    u = x ∨ u = y ∨ u = z := by
  unfold has at *
  grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
theorem pieces_pair (i j : Row) (x y : Socket) (ne : i ≠ j) (xy : x ≠ y)
    (a : x ∈ Patch.cycle i) (b : y ∈ Patch.cycle i)
    (c : x ∈ Patch.cycle j) (d : y ∈ Patch.cycle j) :
    Patch.step i x y ∧ ∀ z ∈ Patch.cycle i, z ∈ Patch.cycle j → z = x ∨ z = y := by
  have test : ∀ i j : Row, i ≠ j → ∀ x ∈ Patch.cycle i, ∀ y ∈ Patch.cycle i,
      x ≠ y → x ∈ Patch.cycle j → y ∈ Patch.cycle j →
      Patch.step i x y ∧ ∀ z ∈ Patch.cycle i, z ∈ Patch.cycle j → z = x ∨ z = y := by
    decide
  exact test i j ne x a y b xy c d

namespace Outline
open scoped Classical

variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool)

theorem outer_or_flip (i : Raw T P) :
    (∃ x y, L.D special i x y ∧ L.Border special x y) ∨
    ∃ s, L.mate s ≠ s ∧ i = atSide s := by
  rcases i with s|s|⟨k,b,p⟩
  · exact .inl ⟨_,_,.inl ⟨rfl,rfl⟩,.opening s⟩
  · by_cases h : L.mate s = s
    · obtain ⟨w,rfl⟩ := (L.fixed _).mp h
      refine .inl ⟨_,_,?_,.right w⟩
      rw [Dexit]
      exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inr ⟨s,h,rfl⟩
  · rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl|rfl|rfl
    · by_cases eq : b = true ∧ p ≠ special
      · obtain ⟨rfl,h⟩ := eq
        refine .inl ⟨_,_,?_,.bridge p h⟩
        rw [L.Dbridge special h]
        exact .inl ⟨rfl,rfl⟩
      · refine .inl ⟨_,_,?_,.left b p eq⟩
        rw [L.Dentry special b p eq]
        exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inl ⟨_,_,.inl ⟨rfl,rfl⟩,.first b p⟩
    · exact .inl ⟨_,_,.inl ⟨rfl,rfl⟩,.second b p⟩

theorem raw_inclusion {i j : Raw T P} (h : ∀ x, L.uses special i x → L.uses special j x) :
    i = j := by
  rcases L.outer_or_flip special i with ⟨x,y,d,b⟩|⟨s,m,rfl⟩
  · obtain ⟨ne,u,v⟩ := (L.face_edges special i x y).mp (.inl d)
    rcases (L.face_edges special j x y).mpr ⟨ne,h _ u,h _ v⟩ with a|a
    · exact L.edge_injective special d a
    · exact ((L.boundary_count special b).2 ⟨j,a⟩).elim
  · have e : L.D special (atSide s) (H (L.mate s)) (H s) := by
      rw [L.Dflip special m]
      exact .inl ⟨rfl,rfl⟩
    have et : L.D special (atSide (L.mate s)) (H s) (H (L.mate s)) := by
      rw [L.Dflip special (L.mate_free m),L.reverse]
      exact .inl ⟨rfl,rfl⟩
    obtain ⟨ne,u,v⟩ := (L.face_edges special _ _ _).mp (.inl e)
    rcases (L.face_edges special j _ _).mpr ⟨ne,h _ u,h _ v⟩ with a|a
    · exact L.edge_injective special e a
    · obtain rfl := L.edge_injective special a et
      have jlow := h (L.low s)
      simp [uses,L.roof_flip special m,L.roof_flip special (L.mate_free m),flip,Triangle.has,
        low,L.ends s m,L.low_distinct s] at jlow

theorem raw_clean : Clean (L.uses special) (L.adjacent special) := by
  intro i j x y ne xy a b c d
  refine ⟨⟨i,(L.face_edges special i x y).mpr ⟨xy,a,b⟩⟩,?_⟩
  intro z h k
  by_contra bad
  apply ne
  apply L.raw_inclusion special
  intro u q
  rcases Triangle.cover a b h xy (fun e => bad (.inl e)) (fun e => bad (.inr e)) u q
    with rfl|rfl|rfl
  · exact c
  · exact d
  · exact k

theorem inner_corner (i : Raw T P) : ∃ x, L.uses special i x ∧ ¬outer x := by
  rcases i with s|s|⟨k,b,p⟩
  · exact ⟨H s,.inr (.inl rfl),fun h => h⟩
  · by_cases e : L.mate s = s
    · obtain ⟨w,rfl⟩ := (L.fixed _).mp e
      refine ⟨H (L.wall w),?_,fun h => h⟩
      rw [uses,roof_wall]
      exact .inl rfl
    · refine ⟨H s,?_,fun h => h⟩
      rw [uses,L.roof_flip special e]
      exact .inl rfl
  · refine ⟨H (L.wall (host special b p)),?_,fun h => h⟩
    rcases (by decide : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2) k with rfl|rfl|rfl
    · simp only [uses,roof,notch,entryFan]
      split
      · exact .inr (.inr rfl)
      · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inr rfl)

theorem two_outer {i : Raw T P} {x y z : Corner V T P}
    (a : L.uses special i x) (b : L.uses special i y) (c : L.uses special i z)
    (xy : x ≠ y) (hx : outer x) (hy : outer y) (hz : outer z) : z = x ∨ z = y := by
  by_contra bad
  obtain ⟨u,h,no⟩ := L.inner_corner special i
  rcases Triangle.cover a b c xy (fun e => bad (.inl e)) (fun e => bad (.inr e)) u h with
    rfl|rfl|rfl <;> contradiction

theorem old_shared {i j : Piece P sel} {x : Vertex V P sel}
    (ne : source sel i ≠ source sel j) (h : L.holds special sel order i x)
    (k : L.holds special sel order j x) :
    ∃ u, corner u = x := by
  rcases i with u|⟨l,c⟩
  · obtain ⟨z,_,e⟩ := h
    exact ⟨z,e⟩
  · obtain ⟨a|⟨m,l⟩,_,rfl⟩ := h
    · exact ⟨orig (L.arranged special sel order c) a,rfl⟩
    · exact (ne (L.only_cell special sel order (c := c) (m := m) (t := l) k).symm).elim

theorem mesh_clean : Clean (L.holds special sel order) (L.edge special sel order) := by
  intro f g x y ne xy a b c d
  by_cases eq : source sel f = source sel g
  · rcases g with j|⟨l,i⟩
    · exact (ne (source_intact sel eq)).elim
    · obtain ⟨k,rfl⟩ := source_cell sel (c := i) eq
      obtain ⟨u,hu,rfl⟩ := a
      obtain ⟨v,hv,rfl⟩ := b
      have kl : k ≠ l := fun h => ne (by rw [h])
      have uv : u ≠ v := fun h => xy (congrArg _ h)
      obtain ⟨e,only⟩ := pieces_pair k l u v kl uv hu hv
        ((L.for_cell special sel order l i u).mp c) ((L.for_cell special sel order l i v).mp d)
      refine ⟨.inr ⟨_,_,_,_,e,rfl,rfl⟩,?_⟩
      rintro z ⟨w,hw,rfl⟩ q
      exact (only w hw ((L.for_cell special sel order l i w).mp q)).imp
        (congrArg (L.stamp special sel order i)) (congrArg (L.stamp special sel order i))
  · obtain ⟨u,rfl⟩ := L.old_shared special sel order eq a c
    obtain ⟨v,rfl⟩ := L.old_shared special sel order eq b d
    have uv : u ≠ v := fun h => xy (congrArg _ h)
    obtain ⟨e,only⟩ := L.raw_clean special _ _ u v eq uv
      (L.project special sel order a) (L.project special sel order b)
      (L.project special sel order c) (L.project special sel order d)
    refine ⟨.inl ⟨u,v,e,rfl,rfl⟩,?_⟩
    intro z p q
    obtain ⟨w,rfl⟩ := L.old_shared special sel order eq p q
    exact (only w (L.project special sel order p) (L.project special sel order q)).imp
      (congrArg corner) (congrArg corner)

end Outline
end VertexDecision.Cap

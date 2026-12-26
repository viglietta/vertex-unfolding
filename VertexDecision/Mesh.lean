import VertexDecision.Fan
import VertexDecision.PatchIncidence

noncomputable section
namespace VertexDecision.Cap
open Flare Relation Patch
open scoped Classical

variable {V T P C : Type} {r : T}

theorem Patch.corner_ne (x : Corner V T P) (k : Row) (j : C) (t : Fin 3) :
    (corner x : Point V T P C) ≠ .inr (t,Patch.tag k j) := by
  cases x with
  | inl _ => simp [corner]
  | inr h => exact fun e => tag_disjoint k j h.2 (Prod.mk.inj (Sum.inr.inj e)).2.symm

theorem Patch.orig_iff (τ : Triangle V T P) (b : Bool) (x : Corner V T P) :
    (∃ k, orig (τ.order b) k = x) ↔ τ.has x := by
  constructor
  · rintro ⟨k,rfl⟩
    rcases (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) k with rfl|rfl|rfl <;>
      cases b <;> simp [orig,Triangle.order,Triangle.has]
  · rintro (rfl|rfl|rfl) <;> cases b <;>
      first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩

namespace Outline

variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool)

abbrev Piece (P : Type) (sel : Nonroot r → Fin 3) := Join r P ⊕ Row × Ordinary P sel
abbrev Vertex (V P : Type) (sel : Nonroot r → Fin 3) := Point V T P (Ordinary P sel)

def source : Piece P sel → Raw T P
  | .inl j => chosen sel j
  | .inr (_,c) => c.val

def stamp (c : Ordinary P sel) := put (L.arranged special sel order c) c

theorem stamp_inj (c : Ordinary P sel) : Function.Injective (L.stamp special sel order c) :=
  put_injective ((L.roof_proper special c.val).order _) c

def holds : Piece P sel → Vertex V P sel → Prop
  | .inl j, v => ∃ x, L.uses special (chosen sel j) x ∧ corner x = v
  | .inr (k,c), v => ∃ x ∈ Patch.cycle k, L.stamp special sel order c x = v

def edge (x y : Vertex V P sel) :=
  (∃ a b, L.adjacent special a b ∧ corner a = x ∧ corner b = y) ∨
  ∃ k c a b, Patch.step k a b ∧ L.stamp special sel order c a = x ∧
    L.stamp special sel order c b = y

theorem chosen_ne (j : Join r P) (c : Ordinary P sel) : chosen sel j ≠ c.val :=
  fun e => c.property ⟨j,e⟩

theorem source_intact {f : Piece P sel} {j : Join r P}
    (h : source sel f = chosen sel j) : f = .inl j := by
  rcases f with i|⟨k,c⟩
  · exact congrArg Sum.inl (chosen_injective sel h)
  · exact (chosen_ne sel j c h.symm).elim

theorem source_cell {f : Piece P sel} {c : Ordinary P sel} (h : source sel f = c.val) :
    ∃ k, f = .inr (k,c) := by
  rcases f with i|⟨k,d⟩
  · exact (chosen_ne sel i c h).elim
  · exact ⟨k,congrArg Sum.inr (Prod.ext rfl (Subtype.ext h))⟩

theorem for_cell (k : Row) (c : Ordinary P sel) (a : Socket) :
    L.holds special sel order (.inr (k,c)) (L.stamp special sel order c a) ↔ a ∈ Patch.cycle k := by
  constructor
  · rintro ⟨b,hb,e⟩
    exact (L.stamp_inj special sel order c e) ▸ hb
  · exact fun h => ⟨a,h,rfl⟩

theorem only_cell {f : Piece P sel} {c : Ordinary P sel} {m : Row} {t : Fin 3}
    (h : L.holds special sel order f (.inr (t,Patch.tag m c))) :
    source sel f = c.val := by
  rcases f with j|⟨k,d⟩
  · obtain ⟨x,_,e⟩ := h
    exact (corner_ne x m c t e).elim
  · obtain ⟨a|⟨n,s⟩,_,e⟩ := h
    · exact (corner_ne _ m c t e).elim
    · change (Sum.inr (s,Patch.tag n d) : Vertex V P sel) = .inr (t,Patch.tag m c) at e
      exact congrArg Subtype.val (tag_inj (Prod.mk.inj (Sum.inr.inj e)).2).2

theorem project {f : Piece P sel} {x : Corner V T P}
    (h : L.holds special sel order f (corner x)) :
    L.uses special (source sel f) x := by
  rcases f with j|⟨k,c⟩
  · obtain ⟨y,hy,e⟩ := h
    exact (corner_injective e) ▸ hy
  · obtain ⟨a|⟨m,t⟩,_,e⟩ := h
    · exact (orig_iff (L.roof special c.val) (order c) x).mp
        ⟨a,corner_injective (C := Ordinary P sel) e⟩
    · exact (corner_ne x m c t e.symm).elim

def Touch (x y : Vertex V P sel) (f : Piece P sel) :=
  L.holds special sel order f x ∧ L.holds special sel order f y

theorem lift_edge (i : Raw T P) (x y : Corner V T P) (ne : x ≠ y)
    (hx : L.uses special i x) (hy : L.uses special i y) :
    ∃! f, source sel f = i ∧ L.Touch special sel order (corner x) (corner y) f := by
  by_cases intact : i ∈ Set.range (chosen (P := P) sel)
  · obtain ⟨j,rfl⟩ := intact
    exact ⟨.inl j,⟨rfl,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,fun _ hf => source_intact sel hf.1⟩
  let c : Ordinary P sel := ⟨i,intact⟩
  obtain ⟨a,rfl⟩ := (orig_iff (L.roof special i) (order c) x).mpr hx
  obtain ⟨b,rfl⟩ := (orig_iff (L.roof special i) (order c) y).mpr hy
  have ab : a ≠ b := fun e => ne (congrArg (orig _) e)
  obtain ⟨k,_,uni⟩ := original_edge a b ab
  refine ⟨.inr (k,c),⟨rfl,?_,?_⟩,?_⟩
  · exact (L.for_cell special sel order k c (.inl a)).mpr ((uni k).mpr rfl).1
  · exact (L.for_cell special sel order k c (.inl b)).mpr ((uni k).mpr rfl).2
  · rintro f ⟨eq,hx',hy'⟩
    obtain ⟨l,rfl⟩ := source_cell sel (c := c) eq
    have e := (uni l).mp ⟨(L.for_cell special sel order l c (.inl a)).mp hx',
      (L.for_cell special sel order l c (.inl b)).mp hy'⟩
    exact congrArg Sum.inr (Prod.ext e rfl)

theorem old_border {x y : Corner V T P} (b : L.Border special x y) :
    ∃! f, L.Touch special sel order (corner x) (corner y) f := by
  obtain ⟨⟨i,e,only⟩,none⟩ := L.boundary_count special b
  have h := (L.face_edges special i x y).mp (.inl e)
  obtain ⟨f,⟨_,m⟩,u⟩ := L.lift_edge special sel order i x y h.1 h.2.1 h.2.2
  refine ⟨f,m,?_⟩
  intro g p
  have sg := (L.face_edges special (source sel g) x y).mpr
    ⟨h.1,L.project special sel order p.1,L.project special sel order p.2⟩
  exact u g ⟨only _ (sg.resolve_right (fun n => none ⟨_,n⟩)),p⟩

theorem old_internal {x y : Corner V T P} {i : Raw T P}
    (a : L.D special i x y) (b : ¬ L.Border special x y) :
    ExactlyTwo (L.Touch special sel order (corner x) (corner y)) := by
  obtain ⟨j,ne,e,owners⟩ := L.interior_count special a b
  have h := (L.face_edges special i x y).mp (.inl a)
  have k := (L.face_edges special j x y).mp (.inr e)
  obtain ⟨f,⟨fi,m⟩,uf⟩ := L.lift_edge special sel order i x y h.1 h.2.1 h.2.2
  obtain ⟨g,⟨gj,n⟩,ug⟩ := L.lift_edge special sel order j x y h.1 k.2.1 k.2.2
  refine ⟨f,g,fun eq => ne (gj.symm.trans ((congrArg (source sel) eq.symm).trans fi)),?_⟩
  intro r
  constructor
  · intro t
    rcases (owners _).mp ⟨L.project special sel order t.1,L.project special sel order t.2⟩ with l|l
    · exact .inl (uf r ⟨l,t⟩)
    · exact .inr (ug r ⟨l,t⟩)
  · rintro (rfl|rfl)
    · exact m
    · exact n

theorem local_touch (c : Ordinary P sel) (k : Row) (x y : Socket) :
    L.Touch special sel order (L.stamp special sel order c x)
      (L.stamp special sel order c y) (.inr (k,c)) ↔ together x y k :=
  and_congr (L.for_cell special sel order k c x) (L.for_cell special sel order k c y)

theorem counts_in_cell (c : Ordinary P sel) {i : Row} {x y : Socket}
    (e : Patch.step i x y) (new : (∃ z, x = .inr z) ∨ (∃ z, y = .inr z)) :
    let t := L.Touch special sel order (L.stamp special sel order c x)
      (L.stamp special sel order c y)
    (((x,y) ∈ perimeter ∨ (y,x) ∈ perimeter) ∧ ∃! f, t f) ∨
      (((x,y) ∉ perimeter ∧ (y,x) ∉ perimeter) ∧ ExactlyTwo t) := by
  let t := L.Touch special sel order (L.stamp special sel order c x)
    (L.stamp special sel order c y)
  have belong (f : Piece P sel) (a : t f) : ∃ k, f = .inr (k,c) := by
    apply source_cell sel
    rcases new with ⟨⟨m,l⟩,rfl⟩|⟨⟨m,l⟩,rfl⟩
    · exact L.only_cell special sel order (m := m) (t := l) a.1
    · exact L.only_cell special sel order (m := m) (t := l) a.2
  have test (k : Row) : t (.inr (k,c)) ↔ together x y k :=
    L.local_touch special sel order c k x y
  rcases local_counts e with ⟨_,h,⟨p,q⟩|⟨p,k,d,_,q⟩⟩
  · refine .inl ⟨p,.inr (i,c),(test i).mpr h,?_⟩
    intro f a
    obtain ⟨l,rfl⟩ := belong f a
    exact congrArg Sum.inr (Prod.ext ((q l).mp ((test l).mp a)) rfl)
  · refine .inr ⟨p,.inr (i,c),.inr (k,c),fun eq => d (Prod.mk.inj (Sum.inr.inj eq)).1.symm,?_⟩
    intro f
    constructor
    · intro a
      obtain ⟨l,rfl⟩ := belong f a
      rcases (q l).mp ((test l).mp a) with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl|rfl)
      · exact (test i).mpr h
      · exact (test k).mpr ((q k).mpr (.inr rfl))

theorem counts_old {x y : Corner V T P} (a : L.adjacent special x y) :
    (∃! f, L.Touch special sel order (corner x) (corner y) f) ∨
      ExactlyTwo (L.Touch special sel order (corner x) (corner y)) := by
  obtain ⟨i,e|e⟩ := a
  · by_cases b : L.Border special x y
    · exact .inl (L.old_border special sel order b)
    · exact .inr (L.old_internal special sel order e b)
  · have rev : L.Touch special sel order (corner x) (corner y) =
        L.Touch special sel order (corner y) (corner x) := by
      funext f
      exact propext and_comm
    rw [rev]
    by_cases b : L.Border special y x
    · exact .inl (L.old_border special sel order b)
    · exact .inr (L.old_internal special sel order e b)

theorem mesh_counts {x y : Vertex V P sel} (h : L.edge special sel order x y) :
    (∃! f, L.Touch special sel order x y f) ∨ ExactlyTwo (L.Touch special sel order x y) := by
  rcases h with ⟨x,y,a,rfl,rfl⟩ | ⟨k,c,a,b,e,rfl,rfl⟩
  · exact L.counts_old special sel order a
  by_cases new : (∃ z, a = .inr z) ∨ (∃ z, b = .inr z)
  · rcases L.counts_in_cell special sel order c e new with ⟨_,u⟩|⟨_,v⟩
    · exact .inl u
    · exact .inr v
  rcases a with a|a
  · rcases b with b|b
    · let f := (Sum.inr (k,c) : Piece P sel)
      let τ := L.arranged special sel order c
      have p := local_counts e
      have hx : L.holds special sel order f (corner (orig τ a)) :=
        (L.for_cell special sel order k c (.inl a)).mpr p.2.1.1
      have hy : L.holds special sel order f (corner (orig τ b)) :=
        (L.for_cell special sel order k c (.inl b)).mpr p.2.1.2
      have ne : orig τ a ≠ orig τ b :=
        (orig_injective ((L.roof_proper special c.val).order (order c))).ne
          (fun q => p.1 (congrArg Sum.inl q))
      exact L.counts_old special sel order (x := orig τ a) (y := orig τ b)
        ⟨_,(L.face_edges special _ _ _).mpr
          ⟨ne,L.project special sel order hx,L.project special sel order hy⟩⟩
    · exact (new (.inr ⟨b,rfl⟩)).elim
  · exact (new (.inl ⟨a,rfl⟩)).elim

end Outline
end VertexDecision.Cap

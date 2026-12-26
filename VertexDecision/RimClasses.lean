import VertexDecision.RimClassArc
import VertexDecision.Noncrossing

noncomputable section
namespace VertexDecision.Rim
open Flare Relation DiskSection.Seats
open scoped Classical

variable {V F : Type} [Fintype V] [Fintype F] {face : F → V3 → Prop}
    {pos : V → V3} {uses : F → V → Prop} {adj : V → V → Prop}
    (sphere : PolyhedralSphere face pos uses adj) {i : V}

include sphere in
theorem tour_at (x : V) : Nonempty (Tour (linkEdges uses adj x)) := by
  obtain ⟨f,inc⟩ := sphere.surface x
  obtain ⟨a,b,ne,both⟩ := sphere.twoSides x f inc
  let line : ℕ → F ⊕ V := fun k => if k = 0 then .inr a else if k = 1 then .inl f else .inr b
  have walk : Chain (linkEdges uses adj x) 2 line := by
    constructor
    · intro j k p q e
      interval_cases j <;> interval_cases k <;> simp [line,ne,ne.symm] at *
    · intro j u
      interval_cases j
      · exact ⟨inc,(both a).mpr (.inl rfl)⟩
      · exact ⟨inc,(both b).mpr (.inr rfl)⟩
  obtain ⟨t,_⟩ := walk.complete (sphere_regular sphere x) (by decide)
  exact ⟨t⟩

include sphere in
theorem reach_at (t : Tour (linkEdges uses adj i)) {f : F} (h : uses f i) :
    ReflTransGen (linkEdges uses adj i) (t.f 0) (.inl f) := by
  apply sphere.links i (t.f 0) (.inl f) _ h
  have e := t.path.step 0 (by have := t.long; omega)
  generalize t.f 0 = a at e ⊢
  generalize t.f (0+1) = b at e
  rcases a with a|a <;> rcases b with b|b
  · contradiction
  · exact e.1
  · exact e.2.1
  · contradiction

def Groups (uses : F → V → Prop) (adj : V → V → Prop)
    (available : V → F → F → Prop) : Prop :=
  ∃ group : V → F → F → Prop,
    (∀ i, Equivalence (group i)) ∧
    (∀ i f g, f ≠ g → group i f g → available i f g) ∧
    (∀ i (t : Tour (linkEdges uses adj i)) f g p q,
      group i f g → group i p q → ¬group i f p →
      ¬interlace (t.rank (.inl f)) (t.rank (.inl g)) (t.rank (.inl p)) (t.rank (.inl q))) ∧
    ∀ f g, ReflTransGen (fun a b => ∃ i, group i a b) f g

variable {J : F → F → Prop} {d : Development (FaceOn pos uses)}

include sphere in
theorem NoncrossingAt.groups (t : Tour (linkEdges uses adj i))
    (live : ∀ f g, J f g → uses f i ∧ uses g i)
    (h : NoncrossingAt uses adj i J)
    (f g p q : F) (fg : Same J f g) (pq : Same J p q) (diff : ¬Same J f p) :
    ¬interlace (t.rank (.inl f)) (t.rank (.inl g)) (t.rank (.inl p)) (t.rank (.inl q)) := by
  have walk {a b} (k : J a b ∨ J b a) :
      ReflTransGen (linkEdges uses adj i) (t.f 0) (.inl a) :=
    reach_at sphere t (k.elim (fun e => (live _ _ e).1) (fun e => (live _ _ e).2))
  refine classes_clear (fun z => t.rank (.inl z)) ?_ ?_ fg pq diff
  · intro a b j z e
    exact Sum.inl.inj (t.rank_unique (walk j) e)
  · intro a b x y ab xy ax ay bx by'
    exact t.no_weave (walk (.inl ab)) (walk (.inr ab)) (walk (.inl xy)) (walk (.inr xy))
      (h a b x y ab xy ax ay bx by')

omit [Fintype F] [Fintype V] in
theorem Same.coincides (ok : ∀ f g, J f g → Dilation.coincidences d i f g)
    {f g : F} (ne : f ≠ g) (w : Same J f g) : Dilation.coincidences d i f g := by
  unfold Same at w
  induction w with
  | refl => exact (ne rfl).elim
  | @tail g k path step ih =>
    have a : Dilation.coincidences d i g k := by
      rcases step with u|u
      · exact ok g k u
      obtain ⟨x,y,e⟩ := ok _ _ u
      exact ⟨y,x,e.symm⟩
    by_cases eq : f = g
    · exact eq.symm ▸ a
    exact ⟨(ih eq).1,a.2.1,(ih eq).2.2.trans a.2.2⟩

include sphere in
theorem Hinges.to_groups (h : Hinges uses adj (Dilation.coincidences d)) :
    Groups uses adj (Dilation.coincidences d) := by
  obtain ⟨j,ok,safe,conn⟩ := h
  refine ⟨fun i => Same (j i),fun i => Same.equivalence _,?_,?_,?_⟩
  · intro i f g n e
    exact Same.coincides (ok i) n e
  · intro i t
    exact NoncrossingAt.groups sphere t (fun f g h => ⟨(ok i f g h).1,(ok i f g h).2.1⟩)
      (safe i)
  · intro f g
    refine ReflTransGen.mono ?_ f g (conn f g)
    rintro a b ⟨i,e⟩
    exact ⟨i,ReflTransGen.single e⟩

namespace Centers
omit [Fintype F] [Fintype V]
variable {g : F → F → Prop} (e : Equivalence g)

def representative (e : Equivalence g) (x : F) : F :=
  Classical.choose (show ∃ y, g x y from ⟨x,e.refl x⟩)

theorem belongs (x : F) : g x (representative e x) :=
  Classical.choose_spec (show ∃ y, g x y from ⟨x,e.refl x⟩)

theorem same {x y : F} (xy : g x y) : representative e x = representative e y := by
  have t : g x = g y :=
    funext fun z => propext ⟨fun v => e.trans (e.symm xy) v,fun v => e.trans xy v⟩
  unfold representative
  exact (show ∀ (p q : F → Prop) (_ : ∃ i, p i) (_ : ∃ i, q i), p = q →
    Classical.choose (show ∃ i, p i from by assumption) =
    Classical.choose (show ∃ i, q i from by assumption) from
      fun p q _ _ h => by subst q; rfl) (g x) (g y) ⟨x,e.refl x⟩ ⟨y,e.refl y⟩ t

def spoke (e : Equivalence g) (x y : F) := x ≠ y ∧ representative e x = y

theorem spoke.group {x y : F} (u : spoke e x y) : g x y :=
  u.2 ▸ belongs e x

theorem span {x y} (u : g x y) :
    Same (spoke e) x y := by
  have one (z : F) : Same (spoke e) z (representative e z) := by
    by_cases h : z = representative e z
    · exact h ▸ ReflTransGen.refl
    exact ReflTransGen.single (.inl ⟨h,rfl⟩)
  have h := one y
  rw [← same e u] at h
  exact (one x).chain h.flip

end Centers

include sphere in
theorem Groups.to_hinges (h : Groups uses adj (Dilation.coincidences d)) :
    Hinges uses adj (Dilation.coincidences d) := by
  obtain ⟨group,e,ok,clean,conn⟩ := h
  let star := fun i => Centers.spoke (e i)
  have chosen (i f g) (u : star i f g) : Dilation.coincidences d i f g :=
    ok i f g u.1 (Centers.spoke.group _ u)
  refine ⟨star,chosen,?_,?_⟩
  · intro i f g p q fg pq fp fq gp gq
    obtain ⟨t⟩ := tour_at sphere i
    have diff : ¬group i f p := fun x =>
      gq (fg.2.symm.trans ((Centers.same (e i) x).trans pq.2))
    exact t.bypass (reach_at sphere t (chosen i _ _ fg).1)
      (reach_at sphere t (chosen i _ _ fg).2.1) (reach_at sphere t (chosen i _ _ pq).1)
      (reach_at sphere t (chosen i _ _ pq).2.1) (fun v => fp (Sum.inl.inj v))
      (fun v => fq (Sum.inl.inj v)) (fun v => gp (Sum.inl.inj v)) (fun v => gq (Sum.inl.inj v))
      (clean i t f g p q (Centers.spoke.group _ fg) (Centers.spoke.group _ pq) diff)
  · intro f g
    induction conn f g with
    | refl => exact .refl
    | @tail a b _ step ih =>
      obtain ⟨i,u⟩ := step
      exact ih.trans (ReflTransGen.mono (fun _ _ k => ⟨i,k⟩) _ _ (Centers.span (e i) u))

include sphere in
theorem opens_iff_groups :
    Opens pos uses adj ↔ Dilation.realizes pos uses (Groups uses adj) := by
  constructor
  · rintro ⟨d,u,h⟩
    exact ⟨d,u,Hinges.to_groups sphere h⟩
  · rintro ⟨d,u,h⟩
    exact ⟨d,u,Groups.to_hinges sphere h⟩

end VertexDecision.Rim

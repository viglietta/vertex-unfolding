import Flare.Surface

noncomputable section
namespace VertexDecision.Topology
open Flare Relation
open scoped Classical

variable {X : Type} {R : X → X → Prop}

def omitAt (R : X → X → Prop) (b x y : X) : Prop := R x y ∧ x ≠ b ∧ y ≠ b

theorem detour {b a z : X}
    (simple : ∀ x, ¬R x x) (both : ∀ x y, R x y → R y x)
    (bypass : ∀ x y, R b x → R b y → ReflTransGen (omitAt R b) x y)
    (path : ReflTransGen R a z) (ha : a ≠ b) (hz : z ≠ b) :
    ReflTransGen (omitAt R b) a z := by
  suffices h : (z ≠ b → ReflTransGen (omitAt R b) a z) ∧
      (z = b → ∀ y, R b y → ReflTransGen (omitAt R b) a y) from h.1 hz
  clear hz
  induction path with
  | refl => exact ⟨fun _ => .refl, fun e => (ha e).elim⟩
  | @tail x y _ hxy ih =>
    constructor
    · intro hy
      by_cases hx : x = b
      · exact ih.2 hx y (hx ▸ hxy)
      · exact (ih.1 hx).tail ⟨hxy, hx, hy⟩
    · rintro rfl w hw
      have hx : x ≠ y := fun e => simple y (e ▸ hxy)
      exact (ih.1 hx).trans (bypass _ _ (both _ _ hxy) hw)

theorem two_exhaust {p : X → Prop} {x y z : X} (h : ExactlyTwo p)
    (hx : p x) (hy : p y) (hne : x ≠ y) (hz : p z) : z = x ∨ z = y := by
  obtain ⟨a,b,_,e⟩ := h
  rcases (e x).mp hx with rfl | rfl <;> rcases (e y).mp hy with rfl | rfl <;>
    rcases (e z).mp hz with rfl | rfl <;> simp_all

variable [Fintype X]

theorem no_single_cut {S : X → Prop} {a b : X}
    (simple : ∀ x, ¬R x x) (both : ∀ x y, R x y → R y x)
    (deg : ∀ x, S x → ExactlyTwo (R x))
    (boundary : ∀ x y, S x ∧ R x y ∧ ¬S y ↔ x = a ∧ y = b) : False := by
  let I (x y : X) : ℕ := if S x ∧ R x y then 1 else 0
  let w (x : X) : ℕ := if S x then 1 else 0
  have rows (x : X) : (∑ y, I x y) = w x + w x := by
    by_cases hx : S x
    · obtain ⟨u,v,hne,h⟩ := deg x hx
      have expand (y : X) : I x y = (if y = u then 1 else 0) + (if y = v then 1 else 0) := by
        by_cases hu : y = u
        · subst y
          simp [I,hx,h,hne]
        · simp [I,hx,h,hu]
      simp [expand, Finset.sum_add_distrib, w, hx]
    · simp [I,w,hx]
  let rank := Fintype.equivFin X
  let K (x y : X) : ℕ := if S x ∧ S y ∧ R x y ∧ rank x < rank y then 1 else 0
  have split (x y : X) : I x y = K x y + K y x +
      (if x = a then (if y = b then 1 else 0) else 0) := by
    by_cases h : x = a ∧ y = b
    · obtain ⟨hx,hxy,hy⟩ := (boundary x y).mpr h
      obtain ⟨rfl,rfl⟩ := h
      simp [I,K,hx,hxy,hy]
    have bo : (if x = a then (if y = b then 1 else 0) else 0 : ℕ) = 0 := by
      split_ifs <;> simp_all
    rw [bo, Nat.add_zero]
    by_cases hxy : R x y
    · have hyx := both x y hxy
      by_cases hx : S x
      · have hy : S y := by
          by_contra hn
          exact h ((boundary x y).mp ⟨hx,hxy,hn⟩)
        have hn : rank x ≠ rank y := fun e => simple y ((rank.injective e) ▸ hxy)
        rcases lt_or_gt_of_ne hn with hlt | hlt <;> simp [I,K,hx,hy,hxy,hyx,hlt,hlt.not_gt]
      · simp [I,K,hx]
    · have hyx : ¬R y x := fun e => hxy (both _ _ e)
      simp [I,K,hxy,hyx]
  have tot : (∑ x, ∑ y, I x y) = (∑ x, w x) + ∑ x, w x := by
    simp [rows, Finset.sum_add_distrib]
  have rev : (∑ x, ∑ y, K y x) = ∑ x, ∑ y, K x y := Finset.sum_comm
  have tot' : (∑ x, ∑ y, I x y) = (∑ x, ∑ y, K x y) + (∑ x, ∑ y, K x y) + 1 := by
    simp_rw [split, Finset.sum_add_distrib]
    rw [rev]
    have one (x : X) : (∑ y, if x = a then (if y = b then 1 else 0) else 0 : ℕ) =
        if x = a then 1 else 0 := by
      by_cases h : x = a <;> simp [h]
    simp [one]
  omega

theorem cycle_detour {b a z : X}
    (simple : ∀ x, ¬R x x) (both : ∀ x y, R x y → R y x)
    (deg : ∀ x y, R x y → ExactlyTwo (R x))
    (path : ReflTransGen R a z) (ha : a ≠ b) (hz : z ≠ b) :
    ReflTransGen (omitAt R b) a z := by
  refine detour simple both ?_ path ha hz
  intro x y hx hy
  by_cases h : x = y
  · subst y
    exact .refl
  by_contra no
  let S (u : X) := ReflTransGen (omitAt R b) x u
  have hx' : x ≠ b := fun e => simple b (e ▸ hx)
  have active (u : X) (hu : S u) : u ≠ b ∧ ExactlyTwo (R u) := by
    cases hu with
    | refl => exact ⟨hx', deg _ _ (both _ _ hx)⟩
    | tail _ e => exact ⟨e.2.2, deg _ _ (both _ _ e.1)⟩
  refine no_single_cut (a := x) (b := b) (S := S) simple both
    (fun u hu => (active u hu).2) ?_
  intro u v
  constructor
  · rintro ⟨hu,e,hv⟩
    have eb : v = b := by
      by_contra hne
      exact hv (hu.tail ⟨e,(active u hu).1,hne⟩)
    subst v
    rcases two_exhaust (deg b x hx) hx hy h (both _ _ e) with eq | eq
    · exact ⟨eq,rfl⟩
    · exact (no (eq ▸ hu)).elim
  · rintro ⟨rfl,rfl⟩
    exact ⟨.refl,both _ _ hx,fun hu => (active _ hu).1 rfl⟩

variable {V F : Type} {uses : F → V → Prop} {adj : V → V → Prop}

structure Incidence (uses : F → V → Prop) (adj : V → V → Prop) : Prop where
  simple : ∀ x, ¬adj x x
  both : ∀ x y, adj x y → adj y x
  twoSides : ∀ x f, uses f x → ExactlyTwo fun y => adj x y ∧ uses f y
  boundary : ∀ f x y, uses f x → uses f y →
    ReflTransGen (fun a b => adj a b ∧ uses f a ∧ uses f b) x y
  shared : ∀ f g a b, f ≠ g → a ≠ b → uses f a → uses f b → uses g a → uses g b → adj a b
  closed : ∀ x y, adj x y → ExactlyTwo fun f => uses f x ∧ uses f y
  links : ∀ x a b, linkNodes uses adj x a → linkNodes uses adj x b →
    ReflTransGen (linkEdges uses adj x) a b

namespace Incidence

theorem link_degree (H : Incidence uses adj) (d : V) (x y : F ⊕ V)
    (e : linkEdges uses adj d x y) : ExactlyTwo (linkEdges uses adj d x) := by
  cases x with
  | inl f =>
    cases y with
    | inl g => exact False.elim e
    | inr v =>
      change uses f d ∧ adj d v ∧ uses f v at e
      obtain ⟨u,w,ne,h⟩ := H.twoSides d f e.1
      refine ⟨.inr u,.inr w,by simpa using ne,?_⟩
      rintro (g | z)
      · simp [linkEdges]
      · simp [linkEdges,e.1,h]
  | inr v =>
    cases y with
    | inr w => exact False.elim e
    | inl f =>
      change uses f d ∧ adj d v ∧ uses f v at e
      obtain ⟨g,k,ne,h⟩ := H.closed d v e.2.1
      refine ⟨.inl g,.inl k,by simpa using ne,?_⟩
      rintro (m | z)
      · simp [linkEdges,e.2.1,h]
      · simp [linkEdges]

theorem choose_blocked (H : Incidence uses adj) (c d : V) :
    ∃ q : F ⊕ V, (∀ v, adj d v → ((Sum.inr v : F ⊕ V) ≠ q ↔ v ≠ c)) ∧
      (∀ f, (Sum.inl f : F ⊕ V) ≠ q → uses f d → uses f c → d = c ∨ adj d c) := by
  by_cases h : d = c ∨ adj d c
  · exact ⟨.inr c, fun _ _ => by simp, fun _ _ _ _ => h⟩
  by_cases hf : ∃ f, uses f d ∧ uses f c
  · obtain ⟨f,hfd,hfc⟩ := hf
    refine ⟨.inl f,?_,?_⟩
    · intro v hv
      have hc : v ≠ c := fun e => h (.inr (e ▸ hv))
      simp [hc]
    · intro g ne hgd hgc
      have gn : g ≠ f := fun e => ne (congrArg Sum.inl e)
      exact .inr (H.shared g f d c gn (fun e => h (.inl e)) hgd hgc hfd hfc)
  · exact ⟨.inr c, fun _ _ => by simp, fun f _ a b => (hf ⟨f,a,b⟩).elim⟩

variable [Fintype V]

theorem face_detour (H : Incidence uses adj) {c d x y : V} {f : F}
    (allow : uses f c → d = c ∨ adj d c)
    (hd : uses f d) (hx : adj d x ∧ uses f x) (hy : adj d y ∧ uses f y)
    (hc : x ≠ c) (hc' : y ≠ c) :
    ReflTransGen (omitAt (omitAt adj c) d) x y := by
  by_cases h : uses f c ∧ adj d c
  · by_cases hxy : x = y
    · subst y
      exact .refl
    rcases two_exhaust (H.twoSides d f hd) hx hy hxy ⟨h.2,h.1⟩ with e | e
    · exact (hc e.symm).elim
    · exact (hc' e.symm).elim
  have keep (p : V) (hp : uses f p) (hne : p ≠ d) : p ≠ c := by
    rintro rfl
    exact h ⟨hp,(allow hp).resolve_left (Ne.symm hne)⟩
  have hxd : x ≠ d := fun e => H.simple d (e ▸ hx.1)
  have hyd : y ≠ d := fun e => H.simple d (e ▸ hy.1)
  have path := H.boundary f x y hx.2 hy.2
  have p := cycle_detour (fun u e => H.simple u e.1)
      (fun u v e => ⟨H.both u v e.1, e.2.2, e.2.1⟩)
      (fun u _ e => ?_) path hxd hyd
  · refine ReflTransGen.mono ?_ x y p
    exact fun a b e => ⟨⟨e.1.1,keep a e.1.2.1 e.2.1,keep b e.1.2.2 e.2.2⟩,e.2⟩
  · obtain ⟨a,b,ne,h⟩ := H.twoSides u f e.2.1
    exact ⟨a,b,ne,fun z => by simpa [e.2.1] using h z⟩

variable [Fintype F]

theorem bypass (H : Incidence uses adj) (c d x y : V) (hx : adj d x) (hy : adj d y)
    (hx' : x ≠ c) (hy' : y ≠ c) :
    ReflTransGen (omitAt (omitAt adj c) d) x y := by
  obtain ⟨q,safe,allow⟩ := H.choose_blocked c d
  have path := H.links d (.inr x) (.inr y) hx hy
  have simple : ∀ u, ¬linkEdges uses adj d u u := by
    rintro (u | u) <;> simp [linkEdges]
  have both : ∀ u v, linkEdges uses adj d u v → linkEdges uses adj d v u := by
    rintro (u | u) (v | v) <;> exact id
  have p := cycle_detour simple both (H.link_degree d) path
    ((safe x hx).mpr hx') ((safe y hy).mpr hy')
  let reachable := ReflTransGen (omitAt (omitAt adj c) d) x
  let P : F ⊕ V → Prop := Sum.elim
    (fun f => ∀ z, adj d z → uses f z → z ≠ c → reachable z) reachable
  suffices ∀ u, ReflTransGen (omitAt (linkEdges uses adj d) q) (.inr x) u → P u by
    exact this (.inr y) p
  intro u hu
  induction hu with
  | refl => exact ReflTransGen.refl
  | @tail a b _ e ih =>
    rcases e with ⟨edge,an,bn⟩
    cases a with
    | inl f =>
      cases b with
      | inl _ => exact False.elim edge
      | inr z =>
        change uses f d ∧ adj d z ∧ uses f z at edge
        exact ih z edge.2.1 edge.2.2 ((safe z edge.2.1).mp bn)
    | inr z =>
      cases b with
      | inr _ => exact False.elim edge
      | inl f =>
        change uses f d ∧ adj d z ∧ uses f z at edge
        change ReflTransGen (omitAt (omitAt adj c) d) x z at ih
        intro w hw hf hc
        exact ih.trans (H.face_detour (allow f bn edge.1) edge.1 edge.2 ⟨hw,hf⟩
          ((safe z edge.2.1).mp an) hc)

theorem threeConnected (H : Incidence uses adj)
    (connected : ∀ a b, ReflTransGen adj a b) :
    ∀ a b c d, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ReflTransGen (fun x y => adj x y ∧ x ≠ c ∧ x ≠ d ∧ y ≠ c ∧ y ≠ d) a b := by
  intro a b c d ac ad bc bd
  have one : ReflTransGen (omitAt adj c) a b := by
    refine detour H.simple H.both ?_ (connected a b) ac bc
    intro x y hx hy
    have hxc : x ≠ c := fun e => H.simple c (e ▸ hx)
    have hyc : y ≠ c := fun e => H.simple c (e ▸ hy)
    exact ReflTransGen.mono (fun _ _ e => e.1) x y (H.bypass c c x y hx hy hxc hyc)
  have two : ReflTransGen (omitAt (omitAt adj c) d) a b := by
    refine detour (fun x e => H.simple x e.1)
      (fun x y e => ⟨H.both _ _ e.1,e.2.2,e.2.1⟩) ?_ one ad bd
    exact fun x y hx hy => H.bypass c d x y hx.1 hy.1 hx.2.2 hy.2.2
  refine ReflTransGen.mono ?_ a b two
  exact fun _ _ e => ⟨e.1.1,e.1.2.1,e.2.1,e.1.2.2,e.2.2⟩

end Incidence
end VertexDecision.Topology

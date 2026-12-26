import VertexDecision.Glue

noncomputable section
namespace VertexDecision.Walls
open Flare Relation

variable {W V B F U : Type}

def feet (σ : W ≃ W) (floor : W → B) (w : W) (b : B) :=
  b = floor w ∨ b = floor (σ w)

def side (σ : W ≃ W) (floor : W → B) (w : W) := floor w ≠ floor (σ w)

structure Base (σ : W ≃ W) (B U : Type) where
  floor : W → B
  plate : U → B → Prop
  distinct : ∀ w v a b, a ≠ b → feet σ floor w a → feet σ floor w b →
    feet σ floor v a → feet σ floor v b → w = v
  supported : ∀ w, side σ floor w →
    ∃! u, plate u (floor w) ∧ plate u (floor (σ w))
  short : ∀ w, side σ floor w ∨ side σ floor (σ w) ∨
    side σ floor (σ (σ w)) ∨ side σ floor (σ (σ (σ w)))
  transitions : ∀ w, side σ floor w →
    floor (σ w) = floor (σ (σ w)) ∧ floor (σ (σ w)) = floor (σ (σ (σ w))) ∧
    floor (σ (σ (σ w))) = floor (σ (σ (σ (σ w))))
  contact : ∀ u v a, u ≠ v → plate u a → plate v a →
    ∃ w, let z := σ (σ (σ (σ w)))
         side σ floor w ∧ side σ floor z ∧ floor (σ w) = a ∧
          ((plate u (floor w) ∧ plate v (floor (σ z))) ∨
           (plate v (floor w) ∧ plate u (floor (σ z))))
  proper : ∀ u v a b, u ≠ v → plate u a → plate v a → plate u b → plate v b → a = b

structure Deck (σ : W ≃ W) (V F : Type) where
  inc : F → V → Prop
  adj : V → V → Prop
  ridge : W → V
  top : W → V → Prop
  unique : Function.Injective ridge
  support : ∀ w v, top w (ridge v) ↔ v = w ∨ v = σ w
  same : ∀ w v x, w ≠ v → top w x → top v x → ∃ u, x = ridge u
  pairUnique : ∀ w v x y, x ≠ y → top w x → top w y → top v x → top v y → w = v
  simple : ∀ x, ¬adj x x
  both : ∀ x y, adj x y → adj y x
  counts : ∀ x y, adj x y → Glue.counts (Glue.onBoth inc x y)
  border : ∀ x y, adj x y → (∃! f, Glue.onBoth inc x y f) → ∃ w, top w x ∧ top w y
  seam : ∀ x y w, x ≠ y → top w x → top w y → (∃ f, Glue.onBoth inc x y f) →
    adj x y ∧ ∃! f, Glue.onBoth inc x y f
  anchor : ∀ w x, top w x → ∃ y, top w y ∧ adj x y
  links : ∀ x a b, linkNodes inc adj x a → linkNodes inc adj x b →
    ReflTransGen (linkEdges inc adj x) a b

abbrev Face (F U W : Type) := F ⊕ U ⊕ W
abbrev Vertex (V B : Type) := V ⊕ B
abbrev Node (F U W V B : Type) := Face F U W ⊕ Vertex V B

variable {σ : W ≃ W} (A : Deck σ V F) (C : Base σ B U)

def uses : Face F U W → Vertex V B → Prop
  | .inl f, .inl x => A.inc f x
  | .inr (.inl u), .inr b => C.plate u b
  | .inr (.inr w), .inl x => A.top w x
  | .inr (.inr w), .inr b => feet σ C.floor w b
  | _, _ => False

def sole (a b : B) := a ≠ b ∧ ∃ w, feet σ C.floor w a ∧ feet σ C.floor w b

def riser (x : V) (b : B) := ∃ w, x = A.ridge w ∧ b = C.floor w

def edge : Vertex V B → Vertex V B → Prop
  | .inl x, .inl y => A.adj x y
  | .inl x, .inr b | .inr b, .inl x => riser A C x b
  | .inr a, .inr b => sole C a b

include C in
theorem no_loop (w : W) : σ w ≠ w := by
  intro e
  have a := C.short w
  simp [side,e] at a

include C in
theorem no_reverse (w : W) : σ (σ w) ≠ w := by
  intro e
  have a := C.short w
  have ne := no_loop C w
  have d : side σ C.floor w := by
    by_contra bad
    have m : C.floor w = C.floor (σ w) := not_not.mp bad
    simp [side,e,m] at a
  exact ne (C.distinct (σ w) w _ _ d (.inr (by rw [e])) (.inl rfl) (.inl rfl) (.inr rfl))

theorem upper_closed {x y : V} (a : A.adj x y) :
    ExactlyTwo (Glue.onBoth (uses A C) (.inl x) (.inl y)) := by
  have ne : x ≠ y := fun e => A.simple y (e ▸ a)
  rcases A.counts x y a with h|two
  · obtain ⟨w,u,v⟩ := A.border _ _ a h
    obtain ⟨f,p,q⟩ := h
    refine ⟨.inl f,.inr (.inr w),by simp,?_⟩
    intro i
    constructor
    · intro hi
      rcases i with g|b|d
      · exact .inl (congrArg Sum.inl (q g hi))
      · exact False.elim hi.1
      · exact .inr (congrArg Sum.inr (congrArg Sum.inr (A.pairUnique d w x y ne hi.1 hi.2 u v)))
    · rintro (rfl|rfl)
      · exact p
      · exact ⟨u,v⟩
  · obtain ⟨f,g,n,h⟩ := two
    have hf := (h f).mpr (.inl rfl)
    have hg := (h g).mpr (.inr rfl)
    refine ⟨.inl f,.inl g,Sum.inl_injective.ne n,?_⟩
    intro i
    constructor
    · intro hi
      rcases i with k|b|d
      · exact ((h k).mp hi).imp (congrArg Sum.inl) (congrArg Sum.inl)
      · exact False.elim hi.1
      · exact (n ((A.seam _ _ d ne hi.1 hi.2 ⟨f,hf⟩).2.unique hf hg)).elim
    · rintro (rfl|rfl)
      · exact hf
      · exact hg

theorem feet_pair {a b : B} {w : W} (ne : a ≠ b)
    (a1 : feet σ C.floor w a) (b1 : feet σ C.floor w b) :
    (a = C.floor w ∧ b = C.floor (σ w)) ∨ (a = C.floor (σ w) ∧ b = C.floor w) := by
  unfold feet at *
  grind

theorem side_pair {a b : B} {w : W} (ne : a ≠ b)
    (a1 : feet σ C.floor w a) (b1 : feet σ C.floor w b) :
    ∃! u, C.plate u a ∧ C.plate u b := by
  rcases feet_pair C ne a1 b1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact C.supported _ ne
  · obtain ⟨u,h,t⟩ := C.supported w (Ne.symm ne)
    exact ⟨u,h.symm,fun v z => t v z.symm⟩

theorem lower_closed {a b : B} (e : sole C a b) :
    ExactlyTwo (Glue.onBoth (uses A C) (.inr a) (.inr b)) := by
  obtain ⟨ne,w,ha,hb⟩ := e
  obtain ⟨u,p,q⟩ := side_pair C ne ha hb
  refine ⟨.inr (.inl u),.inr (.inr w),by simp,?_⟩
  intro i
  constructor
  · intro h
    rcases i with f|v|z
    · exact False.elim h.1
    · exact .inl (congrArg Sum.inr (congrArg Sum.inl (q v h)))
    · exact .inr (congrArg Sum.inr (congrArg Sum.inr (C.distinct z w a b ne h.1 h.2 ha hb)))
  · rintro (rfl|rfl)
    · exact p
    · exact ⟨ha,hb⟩

theorem riser_closed {x : V} {b : B} (e : riser A C x b) :
    ExactlyTwo (Glue.onBoth (uses A C) (.inl x) (.inr b)) := by
  obtain ⟨w,rfl,rfl⟩ := e
  have ne : w ≠ σ.symm w := fun h => no_loop C w (by rw [h,Equiv.apply_symm_apply]; exact h)
  refine ⟨.inr (.inr w),.inr (.inr (σ.symm w)),fun h => ne (Sum.inr.inj (Sum.inr.inj h)),?_⟩
  intro i
  constructor
  · intro p
    rcases i with f|u|v
    · exact False.elim p.2
    · exact False.elim p.1
    · rcases (A.support v w).mp p.1 with h|h
      · exact .inl (congrArg Sum.inr (congrArg Sum.inr h.symm))
      · exact .inr (congrArg Sum.inr (congrArg Sum.inr (σ.eq_symm_apply.mpr h.symm)))
  · rintro (rfl|rfl)
    · exact ⟨(A.support w w).mpr (.inl rfl),.inl rfl⟩
    · exact ⟨(A.support _ _).mpr (.inr (σ.apply_symm_apply w).symm),
        .inr (congrArg C.floor (σ.apply_symm_apply w).symm)⟩

theorem closed (x y : Vertex V B) (e : edge A C x y) :
    ExactlyTwo (fun f => uses A C f x ∧ uses A C f y) := by
  rcases x with x|a <;> rcases y with y|b
  · exact upper_closed A C e
  · exact riser_closed A C e
  · have rev : (fun f => uses A C f (.inr a) ∧ uses A C f (.inl y)) =
        Glue.onBoth (uses A C) (.inl y) (.inr a) := funext fun _ => propext and_comm
    rw [rev]
    exact riser_closed A C e
  · exact lower_closed A C e

theorem simple (x : Vertex V B) : ¬edge A C x x := by
  cases x with
  | inl x => exact A.simple x
  | inr b => exact fun e => e.1 rfl

theorem both (x y : Vertex V B) (e : edge A C x y) : edge A C y x := by
  cases x <;> cases y
  · exact A.both _ _ e
  · exact e
  · exact e
  · obtain ⟨ne,w,a,b⟩ := e
    exact ⟨Ne.symm ne,w,b,a⟩

end VertexDecision.Walls

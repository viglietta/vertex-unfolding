import VertexDecision.Cap

noncomputable section
namespace VertexDecision.Cap
open Relation
open scoped Classical

abbrev Side (T : Type) := Fin 3 × T

def turn {T : Type} (s : Side T) : Side T := (s.1 + 1, s.2)
def prev {T : Type} (s : Side T) : Side T := (s.1 + 2, s.2)

variable {V T P : Type}

@[simp] theorem turn_prev (s : Side T) : turn (prev s) = s := by
  rcases s with ⟨i,t⟩
  revert i
  exact fun i => Prod.ext (show i + 2 + 1 = i from (by decide : ∀ i : Fin 3, i + 2 + 1 = i) i) rfl

@[simp] theorem prev_turn (s : Side T) : prev (turn s) = s := by
  rcases s with ⟨i,t⟩
  exact Prod.ext (show i + 1 + 2 = i from (by decide : ∀ i : Fin 3, i + 1 + 2 = i) i) rfl

theorem turn_ne (s : Side T) : turn s ≠ s := fun e =>
  (by decide : ∀ i : Fin 3, i + 1 ≠ i) s.1 (congrArg Prod.fst e)

theorem turn_injective : Function.Injective (turn (T := T)) :=
  Function.LeftInverse.injective prev_turn

structure Outline (V T P : Type) where
  base : Side T → V
  corners : ∀ t, Function.Injective (fun k => base (k,t))
  wall : Option P → Side T
  mate : Side T → Side T
  reverse : Function.Involutive mate
  fixed : ∀ s, mate s = s ↔ ∃ w, wall w = s
  ends : ∀ s, mate s ≠ s → base (mate s) = base (turn s)
  succ : Option P → Option P
  unique : Function.Injective (base ∘ wall)
  follow : ∀ w, base (turn (wall w)) = base (wall (succ w))
  cycle : ∀ a b, ReflTransGen (fun x y => succ x = y) a b

namespace Outline
variable (L : Outline V T P)

theorem anchored (w : Option P) : L.mate (L.wall w) = L.wall w :=
  (L.fixed _).mpr ⟨w,rfl⟩

theorem wall_injective : Function.Injective L.wall :=
  fun _ _ e => L.unique (congrArg L.base e)

theorem mate_free {s : Side T} (h : L.mate s ≠ s) : L.mate (L.mate s) ≠ L.mate s :=
  L.reverse.injective.ne h

theorem mate_distinct {s : Side T} (h : L.mate s ≠ s) : (L.mate s).2 ≠ s.2 := by
  intro e
  have eq (u v : Side T) (ht : u.2 = v.2) (hp : L.base u = L.base v) : u = v := by
    rcases u with ⟨i,a⟩
    rcases v with ⟨j,b⟩
    change a = b at ht
    subst b
    exact Prod.ext (L.corners a hp) rfl
  have h1 := eq (L.mate s) (turn s) e (L.ends s h)
  have h2 := L.ends (L.mate s) (L.mate_free h)
  rw [L.reverse s,h1] at h2
  have bad := eq s (turn (turn s)) rfl h2
  exact (by decide : ∀ i : Fin 3, i ≠ i + 1 + 1) s.1 (congrArg Prod.fst bad)

def across (a b : T) (k : Fin 3) : Prop :=
  L.mate (k,b) ≠ (k,b) ∧ (L.mate (k,b)).2 = a

def dual (a b : T) : Prop := ∃ k, L.across a b k

def reach (r : T) := ReflTransGen L.dual r

theorem mate_reach {r : T} (s : Side T) (h : L.reach r s.2) :
    L.reach r (L.mate s).2 := by
  by_cases fix : L.mate s = s
  · rwa [fix]
  · exact h.tail ⟨(L.mate s).1,L.mate_free fix,congrArg Prod.snd (L.reverse s)⟩

variable [Fintype T]

theorem reach_succ {r : T} (w : Option P) (h : L.reach r (L.wall w).2) :
    L.reach r (L.wall (L.succ w)).2 := by
  by_contra no
  let Out := {s : Side T // L.reach r s.2 ∧ L.base s = L.base (L.wall (L.succ w))}
  have internal (s : Out) : L.mate s.val ≠ s.val := by
    intro fix
    obtain ⟨v,hv⟩ := (L.fixed _).mp fix
    have ev : v = L.succ w := L.unique ((congrArg L.base hv).trans s.property.2)
    subst v
    exact no (hv.symm ▸ s.property.1)
  let f : Out → Out := fun s =>
    ⟨turn (L.mate s.val),L.mate_reach s.val s.property.1,by
      rw [← L.ends _ (L.mate_free (internal s)),L.reverse]
      exact s.property.2⟩
  have inj : Function.Injective f := by
    intro s t e
    have val : turn (L.mate s.val) = turn (L.mate t.val) := congrArg Subtype.val e
    exact Subtype.ext (L.reverse.injective (turn_injective val))
  let start : Out := ⟨turn (L.wall w),h,L.follow w⟩
  obtain ⟨s,e⟩ := (Finite.surjective_of_injective inj) start
  have val : turn (L.mate s.val) = turn (L.wall w) := congrArg Subtype.val e
  have u := turn_injective val
  exact L.mate_free (internal s) (by rw [u,L.anchored])

def root : T := (L.wall none).2

theorem reach_wall (w : Option P) : L.reach L.root (L.wall w).2 := by
  induction L.cycle none w with
  | refl => exact .refl
  | tail _ e ih =>
    rw [← e]
    exact L.reach_succ _ ih

abbrev Component := {t : T // L.reach L.root t}

def liftRoot : L.Component := ⟨L.root,.refl⟩

def inside (x y : L.Component) := L.dual x.val y.val

omit [Fintype T] in
theorem within (y : L.Component) : ReflTransGen L.inside L.liftRoot y := by
  rcases y with ⟨y,h⟩
  induction h with
  | refl => exact .refl
  | @tail a b path edge ih =>
    exact ih.tail edge

theorem tree_oriented {A E : Type} (G : Links A E) (tree : G.Tree)
    (i j : E) (a : G.left i = G.right j) (b : G.right i = G.left j) : False := by
  apply tree.2 i
  by_cases e : j = i
  · subst j
    rw [a]
  · exact .single ⟨⟨j,e⟩,.inr ⟨b.symm,a.symm⟩⟩

variable [Fintype P]

theorem dual_connected (count : Fintype.card T + 2 = Fintype.card (Option P)) (t : T) :
    L.reach L.root t := by
  obtain ⟨G,tree,edges⟩ := spanning_rooted L.inside L.liftRoot L.within
  let E := Nonroot L.liftRoot
  have crossing (e : E) : ∃ k, L.across (G.left e).val e.val.val k := by
    have q := (edges e).2
    rwa [(edges e).1] at q
  let pick (e : E) : Side T := (Classical.choose (crossing e),e.val.val)
  have internal (e : E) : L.mate (pick e) ≠ pick e := (Classical.choose_spec (crossing e)).1
  have left (e : E) : (L.mate (pick e)).2 = (G.left e).val :=
    (Classical.choose_spec (crossing e)).2
  have right (e : E) : (pick e).2 = (G.right e).val := congrArg Subtype.val (edges e).1.symm
  have inj : Function.Injective pick := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg Prod.snd h))
  have separate (i j : E) : pick i ≠ L.mate (pick j) := by
    intro eq
    apply tree_oriented G tree i j
    · apply Subtype.ext
      rw [← left,eq,L.reverse,right]
    · apply Subtype.ext
      rw [← right,eq,left]
  let label : Option P ⊕ E ⊕ E → Side T := Sum.elim L.wall (Sum.elim pick (L.mate ∘ pick))
  have no_wall (w : Option P) (s : Side T) (hs : L.mate s ≠ s) : L.wall w ≠ s :=
    fun eq => hs ((L.fixed _).mpr ⟨w,eq⟩)
  have distinct : Function.Injective label := by
    rintro (w|i|i) (u|j|j) eq
    · exact congrArg Sum.inl (L.wall_injective eq)
    · exact (no_wall w _ (internal j) eq).elim
    · exact (no_wall w _ (L.mate_free (internal j)) eq).elim
    · exact (no_wall u _ (internal i) eq.symm).elim
    · exact congrArg (fun e => Sum.inr (Sum.inl e)) (inj eq)
    · exact (separate i j eq).elim
    · exact (no_wall u _ (L.mate_free (internal i)) eq.symm).elim
    · exact (separate j i eq.symm).elim
    · exact congrArg (fun e => Sum.inr (Sum.inr e)) (inj (L.reverse.injective eq))
  have alive : ∀ x, L.reach L.root (label x).2 := by
    rintro (w|i|i)
    · exact L.reach_wall w
    · exact i.val.property
    · exact L.mate_reach _ i.val.property
  let put (x : Option P ⊕ E ⊕ E) : Side L.Component := ((label x).1,⟨(label x).2,alive x⟩)
  have mono : Function.Injective put := by
    intro x y eq
    exact distinct (congrArg (fun s : Side L.Component => (s.1,s.2.val)) eq)
  have room := Fintype.card_le_of_injective put mono
  simp only [Side,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at room
  have span : Fintype.card E + 1 = Fintype.card L.Component := by
    convert card_nonroot L.liftRoot using 3
  by_contra miss
  have smaller : Fintype.card L.Component < Fintype.card T :=
    Fintype.card_subtype_lt (x := t) miss
  omega

end Outline
end VertexDecision.Cap

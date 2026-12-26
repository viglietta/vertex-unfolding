import VertexDecision.DiskShortLinkLocal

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

local notation "E28" => L.shellEdge special sel order (standard sel) C count
local notation "U28" => L.shellUses special sel order (standard sel) C count
local notation "OldNode" => IndexF U P sel ⊕ SurfaceV V P B sel
local notation "NewNode" => ShortF U P sel ⊕ ShortV V P B sel
local notation "Path26" => (fun x => ReflTransGen (linkEdges U26 E26 x))

private theorem short_renamed_links {A F G : Type} {inc : F → A → Prop} {adj : A → A → Prop}
    (e : F ≃ G) (links : ∀ x a b, linkNodes inc adj x a → linkNodes inc adj x b →
      ReflTransGen (linkEdges inc adj x) a b)
    (x : A) (a b : G ⊕ A)
    (u : linkNodes (inc ∘ e.symm) adj x a)
    (v : linkNodes (inc ∘ e.symm) adj x b) :
    ReflTransGen (linkEdges (inc ∘ e.symm) adj x) a b := by
  let φ : F ⊕ A → G ⊕ A := Sum.map e id
  let ψ : G ⊕ A → F ⊕ A := Sum.map e.symm id
  have inv (a : G ⊕ A) : φ (ψ a) = a := by cases a <;> simp [φ,ψ]
  have back (a : G ⊕ A) (p : linkNodes (inc ∘ e.symm) adj x a) :
      linkNodes inc adj x (ψ a) := by cases a <;> exact p
  have lift (p q : F ⊕ A) (h : linkEdges inc adj x p q) :
      linkEdges (inc ∘ e.symm) adj x (φ p) (φ q) := by
    cases p <;> cases q <;> simp [φ,linkEdges] at h ⊢ <;> exact h
  have path := ReflTransGen.lift φ lift _ _ (links x _ _ (back a u) (back b v))
  unfold Function.onFun at path
  rwa [inv,inv] at path


theorem short_standard_links (x : SurfaceV V P B sel) (a b : OldNode)
    (h : linkNodes U28 E28 x a) (k : linkNodes U28 E28 x b) :
    ReflTransGen (linkEdges U28 E28 x) a b := by
  have old := (L.full_surface special sel order (standard sel) C count).2.2.2
  exact short_renamed_links (shellEquiv special sel) old x a b h k

def shortSocketNumber : CoreV V P B sel → Fin 3
  | .inl (.inr (i,_)) => i
  | _ => 0

def shortReplace (x : CoreV V P B sel) : OldNode → NewNode
  | .inl (.inl f) => .inl (.inl f)
  | .inl (.inr (d,_)) => .inr (.inl (socket sel d (shortSocketNumber sel x + 1)))
  | .inr (.inl (.inl y)) => .inr (.inl (.inl y))
  | .inr (.inl (.inr (d,_))) => .inr (.inl (socket sel d (shortSocketNumber sel x + 1)))
  | .inr (.inr y) => .inr (.inl (.inr y))

omit [Fintype P] [Fintype T] in
theorem short_retain (x y : CoreV V P B sel) :
    shortReplace (U := U) sel x (.inr (original sel y)) = .inr (.inl y) := by
  cases y <;> rfl

theorem short_backward {x : ShortV V P B sel} {a b : NewNode}
    (h : Path26 x a b) : Path26 x b a := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    apply ReflTransGen.head _ ih
    cases a <;> cases b <;> exact e

theorem short_step {x : CoreV V P B sel} {f : IndexF U P sel} {y : SurfaceV V P B sel}
    (h : U28 f (original sel x)) (a : E28 (original sel x) y) (b : U28 f y) :
    Path26 (.inl x) (shortReplace sel x (.inl f)) (shortReplace sel x (.inr y)) := by
  rcases f with f|⟨d,f⟩
  · obtain ⟨z,hz,rfl⟩ := (L.shell_original special sel order (standard sel) C count f y).mp b
    rw [short_retain]
    exact ReflTransGen.single ⟨h,.inl ⟨_,_,a,rfl,rfl⟩,hz⟩
  obtain ⟨i|i,_,e⟩ := (L.shell_added special sel order (standard sel) C count d f _).mp h
  · have atX : socket sel d i = x := original_inj sel e
    subst x
    obtain ⟨j|j,_,rfl⟩ := (L.shell_added special sel order (standard sel) C count d f y).mp b
    · have diff : i ≠ j := by
        rintro rfl
        exact Walls.simple (L.deck special sel order (standard sel) count C) C _ a
      exact L.short_rim_pair special sel order chart C count g d i (i+1) j
        ((by decide : ∀ i : Fin 3, i ≠ i+1) i) diff
    exact .refl
  cases x <;> cases e

theorem short_convert (x : CoreV V P B sel) (a b : OldNode)
    (h : linkNodes U28 E28 (original sel x) a)
    (k : linkNodes U28 E28 (original sel x) b) :
    Path26 (.inl x) (shortReplace sel x a) (shortReplace sel x b) := by
  have path := L.short_standard_links special sel order C count (original sel x) a b h k
  clear h k
  induction path with
  | refl => exact .refl
  | @tail u v _ e ih =>
    refine ReflTransGen.trans ih ?_
    rcases u with f|y <;> rcases v with w|z <;> simp only [linkEdges] at e
    · exact L.short_step special sel order chart C count g e.1 e.2.1 e.2.2
    exact L.short_backward special sel order chart C count g
      (L.short_step special sel order chart C count g e.1 e.2.1 e.2.2)

end VertexDecision.Cap.Outline

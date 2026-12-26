import VertexDecision.TopPath
import VertexDecision.DiskCycles

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Walls Relation
open scoped Classical

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)
variable [Fintype P] [Fintype T] (C : Walls.Base L.perm B U)
variable (count : Fintype.card T + 2 = Fintype.card (Option P))

local notation "A" => L.deck special sel order chart count C
local notation "E" => Walls.edge A C
local notation "live" => Walls.uses A C

theorem tall_two {w : Option P} {x : UpperV V P sel} (h : L.top special sel w x) :
    ExactlyTwo (fun y => E (.inl x) y ∧ live (Walls.wall w) y) := by
  have tick {v i j} (e : L.Tick special sel v i j) :
      L.allEdges special sel order chart i j ∧ L.top special sel v j := by
    obtain ⟨_,a,b⟩ := L.tick_live special sel order chart e
    exact ⟨b,a⟩
  have back {v i j} (e : L.Tick special sel v i j) :
      L.allEdges special sel order chart j i ∧ L.top special sel v i := by
    obtain ⟨a,_,b⟩ := L.tick_live special sel order chart e
    exact ⟨L.upper_reverse special sel order chart b,a⟩
  have near {v i j} (a : L.top special sel v i)
      (b : L.allEdges special sel order chart i j ∧ L.top special sel v j) :=
    L.tick_rule special sel order chart C a b.2 b.1
  rcases h with rfl|rfl|⟨b,p,k,rfl,hk,rfl⟩
  · refine ⟨.inl (entry special sel w),.inr (C.floor w),by simp,?_⟩
    rintro (y|y)
    · refine ⟨fun a => .inl (congrArg Sum.inl (L.low_neighbor special sel C
        (near (.inl rfl) a))),?_⟩
      rintro (e|e)
      · obtain rfl := Sum.inl.inj e
        exact tick (L.enter_tick special sel w)
      · cases e
    · constructor
      · rintro ⟨⟨u,g,rfl⟩,_⟩
        obtain rfl := L.ridge_inj sel g
        exact .inr rfl
      · rintro (e|e)
        · cases e
        · obtain rfl := Sum.inr.inj e
          exact ⟨⟨w,rfl,rfl⟩,.inl rfl⟩
  · refine ⟨.inl (finish special sel w),.inr (C.floor (L.perm w)),by simp,?_⟩
    rintro (y|y)
    · refine ⟨fun a => .inl (congrArg Sum.inl (L.high_neighbor special sel C
        (near (.inr (.inl rfl)) a))),?_⟩
      rintro (e|e)
      · obtain rfl := Sum.inl.inj e
        exact back (Tick.exit (L := L) (special := special) (sel := sel) w)
      · cases e
    · constructor
      · rintro ⟨⟨u,g,rfl⟩,_⟩
        obtain rfl := L.ridge_inj sel g
        exact .inr rfl
      · rintro (e|e)
        · cases e
        · obtain rfl := Sum.inr.inj e
          exact ⟨⟨L.perm w,rfl,rfl⟩,.inr rfl⟩
  · have solve (a d : UpperV V P sel) (ne : a ≠ d)
        (prev : L.Tick special sel (host special b p) a (upperSlot sel b p k))
        (next : L.Tick special sel (host special b p) (upperSlot sel b p k) d)
        (rule : ∀ y, (L.Tick special sel (host special b p) (upperSlot sel b p k) y ∨
          L.Tick special sel (host special b p) y (upperSlot sel b p k)) → y = a ∨ y = d) :
        ExactlyTwo (fun y => E (.inl (upperSlot sel b p k)) y ∧
          live (Walls.wall (host special b p)) y) := by
      refine ⟨.inl a,.inl d,Sum.inl_injective.ne ne,?_⟩
      rintro (y|y)
      · refine ⟨fun g => (rule y (near (L.tick_live special sel order chart next).1 g)).imp
          (congrArg Sum.inl) (congrArg Sum.inl),?_⟩
        rintro (e|e)
        · obtain rfl := Sum.inl.inj e
          exact back prev
        · obtain rfl := Sum.inl.inj e
          exact tick next
      · exact ⟨fun ⟨⟨i,g,_⟩,_⟩ => (L.not_slot sel i b p k g.symm).elim,fun h => by
          rcases h with h|h <;> cases h⟩
    rcases (by decide : ∀ i : Fin 3, i ≠ 1 → i=0 ∨ i=2) k hk with rfl|rfl
    · refine solve _ _ ?_ (L.prev_tick special sel b p) (.gap b p)
        (fun _ => L.before_slot special sel)
      unfold prevSlot
      split
      · rename_i h
        exact fun e => Bool.false_ne_true ((slot_inj sel e).1.trans h.1)
      · exact L.not_slot sel _ _ _ _
    · refine solve _ _ ?_ (.gap b p) (L.next_tick special sel b p)
        (fun _ => L.after_slot special sel)
      unfold nextSlot
      split
      · rename_i h
        exact fun e => Bool.false_ne_true (h.1.symm.trans (slot_inj sel e).1)
      · exact (L.not_slot sel _ _ _ _).symm

theorem short_two {w : Option P} {x : B} (h : feet L.perm C.floor w x) :
    ExactlyTwo (fun y => E (.inr x) y ∧ live (Walls.wall w) y) := by
  have up (y : UpperV V P sel) :
      (E (.inr x) (.inl y) ∧ live (Walls.wall w) (.inl y)) ↔
      (y = L.ridge sel w ∧ x = C.floor w) ∨
      (y = L.ridge sel (L.perm w) ∧ x = C.floor (L.perm w)) := by
    constructor
    · rintro ⟨⟨i,rfl,rfl⟩,t⟩
      rcases (Walls.Deck.support A w i).mp t with rfl|rfl
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨⟨w,rfl,rfl⟩,.inl rfl⟩
      · exact ⟨⟨L.perm w,rfl,rfl⟩,.inr (.inl rfl)⟩
  have down (y : B) : (E (.inr x) (.inr y) ∧ live (Walls.wall w) (.inr y)) ↔
      x ≠ y ∧ (y = C.floor w ∨ y = C.floor (L.perm w)) :=
    ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,w,h,a.2⟩,a.2⟩⟩
  by_cases eq : C.floor w = C.floor (L.perm w)
  · refine ⟨.inl (L.ridge sel w),.inl (L.ridge sel (L.perm w)),
      Sum.inl_injective.ne (L.ridge_distinct sel C w),?_⟩
    unfold feet at h
    rintro (y|y)
    · dsimp only; rw [up]; simp; grind
    · dsimp only; rw [down]; simp; grind
  · rcases h with rfl|rfl
    · refine ⟨.inl (L.ridge sel w),.inr (C.floor (L.perm w)),by simp,?_⟩
      rintro (y|y)
      · dsimp only; rw [up]; simp [eq]
      · dsimp only; rw [down]; simp; grind
    · refine ⟨.inl (L.ridge sel (L.perm w)),.inr (C.floor w),by simp,?_⟩
      rintro (y|y)
      · dsimp only; rw [up]; simp [Ne.symm eq]
      · dsimp only; rw [down]; simp; grind

theorem wall_circuit (w : Option P) : Circuit (live (Walls.wall w)) E := by
  let R := fun x y => E x y ∧ live (Walls.wall w) x ∧ live (Walls.wall w) y
  let start : Walls.Vertex (UpperV V P sel) B := .inl (L.ridge sel w)
  have above (x) (h : L.top special sel w x) : ReflTransGen R start (.inl x) := by
    apply L.top_reach special sel (w := w) (fun t => ReflTransGen R start (.inl t)) .refl _ _ h
    intro a b t p
    obtain ⟨i,j,e⟩ := L.tick_live special sel order chart t
    exact p.tail ⟨e,i,j⟩
  have visit (x) (h : live (Walls.wall w) x) : ReflTransGen R start x := by
    rcases x with x|x
    · exact above x h
    · change feet L.perm C.floor w x at h
      rcases h with rfl|rfl
      · exact .single ⟨⟨w,rfl,rfl⟩,.inl rfl,.inl rfl⟩
      · exact (above _ (.inr (.inl rfl))).tail
          ⟨⟨L.perm w,rfl,rfl⟩,.inr (.inl rfl),.inr rfl⟩
  have rev (x) (p : ReflTransGen R start x) : ReflTransGen R x start := by
    induction p with
    | refl => exact .refl
    | tail _ h ih => exact .head ⟨Walls.both _ _ _ _ h.1,h.2.2,h.2.1⟩ ih
  refine ⟨⟨start,.inl rfl⟩,?_,fun x y hx hy => (rev x (visit x hx)).trans (visit y hy)⟩
  rintro (x|x) h
  · exact L.tall_two special sel order chart C count h
  · exact L.short_two special sel order chart C count h

end VertexDecision.Cap.Outline

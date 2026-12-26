import VertexDecision.Outer
import VertexDecision.WallLinks

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Relation
open scoped Classical

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)

theorem common_top {w v : Option P} {x : UpperV V P sel} (ne : w ≠ v)
    (a : L.top special sel w x) (b : L.top special sel v x) :
    ∃ u, x = L.ridge sel u := by
  rcases a with e|e|⟨c,p,k,u,_,rfl⟩
  · exact ⟨_,e⟩
  · exact ⟨_,e⟩
  · exact (ne (u.symm.trans ((L.top_slot special sel v c p k).mp b).1)).elim

theorem predecessor (w : Option P) : ∃ u, L.succ u = w := by
  have path := L.cycle (L.succ w) w
  have aux (v : Option P) (h : ReflTransGen (fun a b => L.succ a = b) (L.succ w) v) :
      ∃ u, L.succ u = v := by
    cases h with
    | refl => exact ⟨w,rfl⟩
    | tail _ e => exact ⟨_,e⟩
  exact aux w path

variable [Fintype P]

def perm : Option P ≃ Option P :=
  Equiv.ofBijective L.succ ((Finite.surjective_iff_bijective).mp L.predecessor)

variable (C : Walls.Base L.perm B U)

include C in
theorem unique_top {w v : Option P} {x y : UpperV V P sel} (ne : x ≠ y)
    (a : L.top special sel w x) (b : L.top special sel w y)
    (c : L.top special sel v x) (d : L.top special sel v y) : w = v := by
  by_contra m
  obtain ⟨i,rfl⟩ := L.common_top special sel m a c
  obtain ⟨j,rfl⟩ := L.common_top special sel m b d
  have ij : i ≠ j := fun h => ne (congrArg _ h)
  have cov (t : Option P) (p : L.top special sel t (L.ridge sel i))
      (q : L.top special sel t (L.ridge sel j)) :
      (i = t ∧ j = L.perm t) ∨ (j = t ∧ i = L.perm t) := by
    have u := (L.top_ridge special sel t i).mp p
    have l := (L.top_ridge special sel t j).mp q
    change (i = t ∧ j = L.succ t) ∨ (j = t ∧ i = L.succ t)
    grind
  have nw := Walls.no_reverse C w
  rcases cov w a b with ⟨p,q⟩|⟨p,q⟩ <;> rcases cov v c d with ⟨e,f⟩|⟨e,f⟩ <;> grind

variable [Fintype T]
variable (count : Fintype.card T + 2 = Fintype.card (Option P))

def deck (h : Fintype.card T + 2 = Fintype.card (Option P)) (bands : Walls.Base L.perm B U) :
    Walls.Deck L.perm (UpperV V P sel) (UpperF P sel) where
  inc := L.allUses special sel order chart
  adj := L.allEdges special sel order chart
  ridge := L.ridge sel
  top := L.top special sel
  unique := L.ridge_inj sel
  support := L.top_ridge special sel
  same := fun _ _ _ e => L.common_top special sel e
  pairUnique := fun _ _ _ _ e => L.unique_top special sel bands e
  simple := L.upper_simple special sel order chart
  both := fun _ _ => L.upper_reverse special sel order chart
  counts := fun _ _ => L.all_counts special sel order chart
  border := fun _ _ => L.exposed special sel order chart
  seam := fun _ _ _ e => L.upper_contact special sel order chart e
  anchor := fun _ _ => L.top_support special sel order chart
  links := L.all_links special sel order chart h

include C count in
theorem full_surface :
    let A := L.deck special sel order chart count C
    let uses := Walls.uses A C
    let adj := Walls.edge A C
    (∀ x, ¬ adj x x) ∧ (∀ x y, adj x y → adj y x) ∧
    (∀ x y, adj x y → ExactlyTwo (fun f => uses f x ∧ uses f y)) ∧
    (∀ x a b, linkNodes uses adj x a → linkNodes uses adj x b →
      ReflTransGen (linkEdges uses adj x) a b) :=
  ⟨Walls.simple _ _,Walls.both _ _,Walls.closed _ _,Walls.links _ _⟩

end VertexDecision.Cap.Outline

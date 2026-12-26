import VertexDecision.TreeScan

namespace VertexDecision.Scan
open Relation Cap

variable {V C : Type} [DecidableEq V] (r : V) (z : C) (edges : State V C) (ticks : ℕ)

def record (x : V) := read r z (search r edges ticks) x
def tree : Links V (Nonroot r) := ⟨fun i => (record r z edges ticks i.val).2.1,Subtype.val⟩
def tag (i : Nonroot r) := (record r z edges ticks i.val).2.2
def height (x : V) := (record r z edges ticks x).1

variable [Fintype V]
variable (h : ∀ v, ReflTransGen (linked edges) r v) (enough : Fintype.card V ≤ ticks)

include h enough z

theorem reaches : Complete r (search r edges ticks) := by
  have a := search_correct r z edges h ticks
  have p := a.1.1
  have b := List.toFinset_card_of_nodup p
  have k := Finset.card_le_univ (r::(search r edges ticks).map Arc.dst).toFinset
  rw [b,List.length_cons,List.length_map] at k
  exact a.2.resolve_right (by omega)

theorem selected (i : Nonroot r) :
    Arc.mk ((tree r z edges ticks).left i) i.val (tag r z edges ticks i) ∈ edges ∧
    height r z edges ticks ((tree r z edges ticks).left i) < height r z edges ticks i.val := by
  have j := (search_correct r z edges h ticks).1.2 i.val
    (reaches r z edges ticks h enough i.val) i.property
  exact ⟨j.1,j.2.2⟩

theorem valid : (tree r z edges ticks).Tree := by
  let G := tree r z edges ticks
  have path (x : V) : ReflTransGen G.Adj r x := by
    generalize eq : height r z edges ticks x = n
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases same : x = r
      · subst x; exact .refl
      let i : Nonroot r := ⟨x,same⟩
      have lt : height r z edges ticks (G.left i) < n :=
        (selected r z edges ticks h enough i).2.trans_eq eq
      exact (ih _ lt (G.left i) rfl).tail (G.edge i)
  refine G.tree (fun x y => (G.reverse (path x)).trans (path y)) ?_
  have count {I : Type} (f g : Fintype I) : @Fintype.card I f = @Fintype.card I g :=
    congrArg (@Fintype.card I) (Subsingleton.elim f g)
  exact Eq.trans (congrArg (·+1) (count _ _)) (card_nonroot r)

end VertexDecision.Scan

import VertexDecision.UniversalSocketEmbed

noncomputable section
namespace VertexDecision.Universal.SocketBlock
open Flare Bar Bar.Node Piece Relation Contains

theorem pieces : Fintype.card Piece = 80 := by decide

def next : Piece → Piece
  | rack up i => if i = stem then rack false stem else rack up (parent i)
  | stick => rack false (arm true 17)
  | cap => stick

def height : Piece → ℕ
  | rack up i => depth i + (if up then 1 else 0)
  | stick => 21
  | cap => 22

theorem down (i : Piece) (h : i ≠ rack false stem) :
    height (next i) < height i := by
  cases i with
  | rack up j =>
    by_cases e : j = stem
    · subst j; cases up
      · contradiction
      decide
    rw [next,ite_eq_right e,height,height]
    exact Nat.add_lt_add_right (desc j e) _
  | _ => decide

def span : StrictTree.Tree Piece :=
  ⟨rack false stem,next,fun i => height i,fun i h => by exact_mod_cast down i h⟩

variable {s : ℤ} {k : ℝ} {r : Mark s k} {p : XY}

theorem step {q : Pin Piece} (h : q ∈ (board r p).pins) :
    q.dst ≠ rack false stem ∧ next q.dst = q.src ∧ side q.src = side q.dst := by
  rcases classify _ _ h with rfl|rfl|⟨b,i,e,rfl⟩
  · exact ⟨by nofun,rfl,rfl⟩
  · exact ⟨by nofun,rfl,rfl⟩
  exact ⟨fun g => e (rack.inj g).2,by simp [seam,next,e],rfl⟩

theorem forest {i j : Piece} (h : (board r p).adj i j) :
    span.adj i j ∧ side i = side j := by
  obtain ⟨q,k,e⟩ := h
  obtain ⟨m,n,t⟩ := step k
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨.inr ⟨m,n⟩,t⟩
  exact ⟨.inl ⟨m,n⟩,t.symm⟩

theorem components (r : Mark s k) (p : XY) (i j : Piece) :
    ReflTransGen (board r p).adj i j ↔ side i = side j := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans (forest e).2
  intro h
  have a : ReflTransGen (board r p).adj (rack (side i) stem) i := (own r p).connected i
  have b : ReflTransGen (board r p).adj (rack (side j) stem) j := (own r p).connected j
  have swap {x y : Piece} (k : (board r p).adj x y) : (board r p).adj y x := by
    obtain ⟨q,k,e⟩ := k
    exact ⟨q,k,e.symm⟩
  rw [h] at a
  suffices c : ReflTransGen (board r p).adj i (rack (side j) stem) from c.trans b
  generalize rack (side j) stem = x at a ⊢
  clear h
  induction a with
  | refl => exact .refl
  | tail _ e ih => exact (ReflTransGen.single (swap e)).trans ih

end VertexDecision.Universal.SocketBlock

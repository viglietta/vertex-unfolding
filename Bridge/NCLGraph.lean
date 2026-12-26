import Bridge.NCLWord
import Bridge.Space

namespace Bridge.NCLGraph
open SingleCut SingleCut.Marked Complexity
variable {n : Nat}

def ports : Node (Fin n) → List (Lit (Fin n) × Nat)
  | .orNode a b c => [(a,2),(b,2),(c,2)]
  | .andNode a b c => [(a,2),(b,1),(c,1)]

def ends (w : Fin n → Nat) (i : Fin n) : List (Lit (Fin n) × Nat) :=
  [((i,false),w i),((i,true),w i)]

structure Graph where
  edges : Nat
  I : Instance edges
  weight : Fin edges → Nat
  incidence : (I.nodes.flatMap ports).Perm ((List.finRange edges).flatMap (ends weight))

namespace Graph
variable (G : Graph)

theorem handshake : 3*G.I.nodes.length = 2*G.edges := by
  have a (vs : List (Node (Fin G.edges))) : (vs.flatMap ports).length = 3*vs.length := by
    induction vs with
    | nil => simp
    | cons v vs ih => cases v <;> simp [ports,ih] <;> omega
  have b (xs : List (Fin G.edges)) : (xs.flatMap (ends G.weight)).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons i vs ih => simp [ends,ih]; omega
  have eq := G.incidence.length_eq
  rw [a,b,List.length_finRange] at eq
  exact eq

def word := NCLWord.encode G.I

def turn (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !(x j) else x j

theorem move_iff {P : (Fin n → Bool) → Prop} {x y : Fin n → Bool} :
    Flip P x y ↔ P x ∧ P y ∧ ∃ i, y = turn x i := by
  constructor
  · rintro ⟨a,b,i,diff,fix⟩
    refine ⟨a,b,i,funext fun j => ?_⟩
    by_cases e : j = i
    · subst j
      simp only [turn,ite_true]
      cases h : x i <;> cases k : y i <;> simp_all
    · simpa only [turn,ite_eq_right e] using (fix j e).symm
  · rintro ⟨a,b,i,rfl⟩
    exact ⟨a,b,i,by simp [turn],fun j h => by simp [turn,h]⟩

def move (x y : Fin G.edges → Bool) : Prop :=
  valid G.I.nodes x ∧ valid G.I.nodes y ∧ ∃ i, y = turn x i

def enabled : Prop :=
  ∃ x, Reach G.move G.I.start x ∧ G.move x (turn x G.I.marked)

theorem enabled_iff : G.enabled ↔ G.I.canReverse := by
  have eq : G.move = Flip (valid G.I.nodes) :=
    funext fun _ => funext fun _ => propext move_iff.symm
  unfold enabled
  rw [eq]
  constructor
  · rintro ⟨x,path,last⟩
    by_cases e : x G.I.marked = G.I.start G.I.marked
    · exact ⟨_,path.trans (.single last),by simp [turn,e]⟩
    · exact ⟨x,path,e⟩
  · rintro ⟨y,path,diff⟩
    suffices ∀ a b, Reach (Flip (valid G.I.nodes)) a b → b G.I.marked ≠ a G.I.marked →
        ∃ x, Reach (Flip (valid G.I.nodes)) a x ∧
          Flip (valid G.I.nodes) x (turn x G.I.marked) from this _ _ path diff
    intro a b p
    induction p with
    | refl => exact fun h => (h rfl).elim
    | @step a b c step _ ih =>
      intro ne
      by_cases d : b G.I.marked = a G.I.marked
      · obtain ⟨x,q,h⟩ := ih (by rwa [d])
        exact ⟨x,.step step q,h⟩
      · obtain ⟨_,_,i,rfl⟩ := move_iff.mp step
        have hi : G.I.marked = i := by
          apply Classical.byContradiction
          intro h
          exact d (by simp [turn,h])
        rw [← hi] at step
        exact ⟨a,.refl _,step⟩

theorem encoded : NCLWord.language G.word ↔ G.enabled :=
  (NCLWord.language_encode G.I).trans G.enabled_iff.symm

end Graph

def SourceHard : Prop :=
  ∀ A, TapeSpace.InPSPACE A → ∃ g : Word → Graph,
    PolyTime (fun x => (g x).word) ∧ ∀ x, A x ↔ (g x).enabled

theorem source_transfer (source : SourceHard) (A : Language) (h : TapeSpace.InPSPACE A) :
    PolyRed A NCLWord.language := by
  obtain ⟨g,time,ok⟩ := source A h
  exact ⟨_,time,fun x => (ok x).trans (g x).encoded.symm⟩

end Bridge.NCLGraph

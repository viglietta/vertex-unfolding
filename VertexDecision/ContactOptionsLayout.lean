import VertexDecision.ContactOptions

noncomputable section
namespace VertexDecision.ContactOptions
open Flare StrictTree Relation

variable {F V : Type} {u : F → V → Prop} {z : F → V → V2} {p : V → V3}

def TreeClauses (u : F → V → Prop) (z : F → V → V2) (root : F)
    (r : F → ℝ) (b : F → F → ℝ) : Prop :=
  (∀ i, i ≠ root → ∃ j, 0 < b i j) ∧
  (∀ i j, 0 < b i j → i ≠ root ∧ r j < r i ∧ contact u z i j) ∧
  (∀ i j k, 0 < b i j → 0 < b i k → j = k) ∧
  (∀ i j, i ≠ j → 0 < b i j ∨ 0 < b j i ∨
    Gap (StrictTree.corners u z i) (StrictTree.corners u z j))

theorem real_tree_iff :
    (∃ T, TreeTests u z T) ↔ ∃ root r b, TreeClauses u z root r b := by
  classical
  constructor
  · rintro ⟨T,test⟩
    let b := fun i j => if i ≠ T.root ∧ T.parent i = j then (1:ℝ) else 0
    have mark (i j : F) : 0 < b i j ↔ i ≠ T.root ∧ T.parent i = j := by
      by_cases e : i ≠ T.root ∧ T.parent i = j <;> simp [b,e]
    refine ⟨T.root,T.rank,b,fun i ne => ⟨_,(mark _ _).mpr ⟨ne,rfl⟩⟩,?_,?_,?_⟩
    · intro i j h
      obtain ⟨ne,rfl⟩ := (mark i j).mp h
      have diff : i ≠ T.parent i := fun e => (T.down i ne).ne (congrArg T.rank e.symm)
      exact ⟨ne,T.down i ne,(test _ _ diff).1 (.inl ⟨ne,rfl⟩)⟩
    · intro i j k hj hk
      exact ((mark i j).mp hj).2.symm.trans ((mark i k).mp hk).2
    intro i j ne
    rw [mark,mark]
    by_cases a : T.adj i j
    · exact a.elim Or.inl (fun k => .inr (.inl k))
    exact .inr (.inr ((test i j ne).2 a))
  rintro ⟨root,r,b,cover,live,unique,check⟩
  have pick (i : F) : ∃ j, i ≠ root → 0 < b i j := by
    by_cases e : i = root
    · exact ⟨root,fun ne => (ne e).elim⟩
    obtain ⟨j,h⟩ := cover i e
    exact ⟨j,fun _ => h⟩
  choose par h using pick
  let T : StrictTree.Tree F := ⟨root,par,r,fun i ne => (live i _ (h i ne)).2.1⟩
  have arc (i j : F) (k : 0 < b i j) : i ≠ T.root ∧ T.parent i = j :=
    ⟨(live i j k).1,unique i _ _ (h i (live i j k).1) k⟩
  refine ⟨T,fun i j ne => ⟨?_,?_⟩⟩
  · rintro (⟨a,rfl⟩|⟨a,rfl⟩)
    · exact (live i _ (h i a)).2.2
    obtain ⟨v,g,k,e⟩ := (live j _ (h j a)).2.2
    exact ⟨v,k,g,e.symm⟩
  intro miss
  rcases check i j ne with a|a|a
  · exact (miss (.inl (arc i j a))).elim
  · exact (miss (.inr (arc j i a))).elim
  exact a

def Rules (points tree : Bool) (u : F → V → Prop) (z : F → V → V2) : Prop :=
  (points = true → MatchingPoints u z) ∧ (tree = true → ∃ T, Full u z T)

def Checks (points tree : Bool) (u : F → V → Prop) (z : F → V → V2) : Prop :=
  (points = true → PointTests u z) ∧ (tree = true → ∃ root r b, TreeClauses u z root r b)

theorem rules_iff [Finite V] (paths : Connected u z) (extreme : Extreme u z)
    (points tree : Bool) : Rules points tree u z ↔ Checks points tree u z := by
  unfold Rules Checks
  rw [← real_tree_iff,← point_iff extreme]
  exact and_congr_right' (forall_congr' (fun _ => exists_congr (tree_iff paths)))

theorem strict_iff : Rules true true u z ↔ ∃ T, Exact u z T := by
  simp only [Rules,true_implies,exact_iff_both,exists_and_left]

def placed (p : V → V3) (u : F → V → Prop) (D : Development (FaceOn p u)) :
    F → V → V2 := fun f i => D.place f (p i)

def Opens (p : V → V3) (u : F → V → Prop) (points tree : Bool)
    (extra : (F → V → V2) → Prop) : Prop :=
  ∃ D : Development (FaceOn p u), D.connected ∧ Extreme u (placed p u D) ∧
    extra (placed p u D) ∧ Rules points tree u (placed p u D)

theorem matching_paths (inj : Function.Injective p) (D : Development (FaceOn p u))
    (conn : D.connected) : Connected u (placed p u D) := by
  have sub : D.retained ≤ contact u (placed p u D) := by
    intro i j h
    obtain ⟨x,⟨v,a,rfl⟩,⟨w,b,e⟩,c⟩ := D.contact i j h
    obtain rfl := inj e
    exact ⟨_,a,b,c⟩
  exact fun i j => ReflTransGen.mono sub _ _ (conn i j)

theorem conditions_paths [Fintype F] {root : F} {r : F → ℝ}
    (c : Conditions p u root z r) : Connected u z := by
  apply connected_of_parents _ _ c.2.2
  rintro i j ⟨v,a,b,e⟩
  exact ⟨v,b,a,e.symm⟩

theorem opens_iff [Fintype F] [Finite V] (inj : Function.Injective p) (root : F)
    (points tree : Bool) (extra : (F → V → V2) → Prop) :
    Opens p u points tree extra ↔
    ∃ z r, Conditions p u root z r ∧ VertexTests u z ∧ extra z ∧ Checks points tree u z := by
  constructor
  · rintro ⟨D,conn,extreme,more,rules⟩
    have paths := matching_paths inj D conn
    obtain ⟨r,par⟩ := exists_parents _ root (paths root)
    have conditions : Conditions p u root (placed p u D) r := by
      apply ETR.Hinge.model D (j := fun v i j => Link u (placed p u D) i j v)
      · exact fun _ _ _ h => h
      intro i
      rcases par i with e|⟨j,l,v,h⟩
      · exact .inl e
      exact .inr ⟨j,l,v,.inl h⟩
    exact ⟨_,r,conditions,(vertex_iff _ _).mp extreme,more,
      (rules_iff paths extreme points tree).mp rules⟩
  rintro ⟨z,r,c,v,more,checks⟩
  obtain ⟨D,conn,h⟩ := ETR.Hinge.witness inj c
  have eq : placed p u D = z := funext fun i => funext (h i)
  have extreme := (vertex_iff _ _).mpr v
  refine ⟨D,conn,?_⟩
  rw [eq]
  exact ⟨extreme,more,(rules_iff (conditions_paths c) extreme points tree).mpr checks⟩

end VertexDecision.ContactOptions

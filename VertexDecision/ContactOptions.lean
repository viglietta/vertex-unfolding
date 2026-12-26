import VertexDecision.PlaneBranches
import VertexDecision.HingeMembership

noncomputable section
namespace VertexDecision.ContactOptions
open Flare StrictTree Relation

variable {F V : Type} {u : F → V → Prop} {z : F → V → V2}

def shape (u : F → V → Prop) (z : F → V → V2) (i : F) : Set V2 :=
  convexHull ℝ (StrictTree.corners u z i)

def MatchingPoints (u : F → V → Prop) (z : F → V → V2) : Prop :=
  ∀ i j, i ≠ j → Disjoint (shape u z i) (shape u z j) ∨
    ∃ v, Link u z i j v ∧ shape u z i ∩ shape u z j = {z i v}

def PointTests (u : F → V → Prop) (z : F → V → V2) : Prop :=
  ∀ i j, i ≠ j → Gap (StrictTree.corners u z i) (StrictTree.corners u z j) ∨
    ∃ v, Link u z i j v ∧ PinTest (rest u z i v) (rest u z j v) (z i v)

def Full (u : F → V → Prop) (z : F → V → V2) (T : StrictTree.Tree F) : Prop :=
  ∀ i j, i ≠ j → (T.adj i j ↔ ¬Disjoint (shape u z i) (shape u z j))

def TreeTests (u : F → V → Prop) (z : F → V → V2) (T : StrictTree.Tree F) : Prop :=
  ∀ i j, i ≠ j → (T.adj i j → contact u z i j) ∧
    (¬T.adj i j → Gap (StrictTree.corners u z i) (StrictTree.corners u z j))

def Connected (u : F → V → Prop) (z : F → V → V2) : Prop :=
  ∀ i j, ReflTransGen (contact u z) i j

theorem contact_meets {i j : F} (h : contact u z i j) :
    ¬Disjoint (shape u z i) (shape u z j) := by
  obtain ⟨v,a,b,e⟩ := h
  exact fun d => Set.disjoint_left.mp d
    (subset_convexHull ℝ _ ⟨v,a,rfl⟩) (subset_convexHull ℝ _ ⟨v,b,e.symm⟩)

theorem exact_iff_both (T : StrictTree.Tree F) :
    Exact u z T ↔ MatchingPoints u z ∧ Full u z T := by
  constructor
  · intro h
    constructor
    · intro i j ne
      by_cases e : T.adj i j
      · exact .inr ((h i j ne).1 e)
      exact .inl ((h i j ne).2 e)
    intro i j ne
    constructor
    · intro e
      obtain ⟨v,l,_⟩ := (h i j ne).1 e
      exact contact_meets ⟨v,l⟩
    exact fun meet => Classical.byContradiction fun miss => meet ((h i j ne).2 miss)
  rintro ⟨m,t⟩ i j ne
  refine ⟨fun a => (m i j ne).resolve_left ((t i j ne).mp a),?_⟩
  exact fun a => Classical.byContradiction fun meet => a ((t i j ne).mpr meet)

theorem point_iff [Finite V] (extreme : Extreme u z) :
    MatchingPoints u z ↔ PointTests u z := by
  have fin (i : F) : (StrictTree.corners u z i).Finite := (Set.toFinite _).image _
  have restFin (i : F) (v : V) : (rest u z i v).Finite := (Set.toFinite _).image _
  have single (i j : F) (v : V) (l : Link u z i j v) :
      shape u z i ∩ shape u z j = {z i v} ↔
      PinTest (rest u z i v) (rest u z j v) (z i v) := by
    obtain ⟨a,b,e⟩ := l
    rw [shape,shape,split_corner u z a,split_corner u z b,← e]
    exact (pin_iff (restFin _ _) (restFin _ _) (extreme i v a).1 (extreme j v b).1
      (extreme i v a).2 (by rw [e]; exact (extreme j v b).2)).symm
  unfold MatchingPoints PointTests
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  exact or_congr (gap_iff (fin i) (fin j)).symm
    (exists_congr (fun v => and_congr_right (single i j v)))

theorem forced_parent {J : F → F → Prop} {T : StrictTree.Tree F}
    (paths : ∀ a b, ReflTransGen J a b)
    (sym : ∀ a b, J a b → J b a)
    (sub : ∀ a b, a ≠ b → J a b → T.adj a b)
    (x : F) (ne : x ≠ T.root) : J x (T.parent x) := by
  let up := fun a b => a ≠ T.root ∧ T.parent a = b
  let below := fun a => ReflTransGen up a x
  by_contra miss
  have step (a b : F) (e : up a b) (j : J a b) : below a ↔ below b := by
    constructor
    · intro h
      rcases h.cases_head with rfl|⟨c,k,path⟩
      · exact False.elim (miss (e.2.symm ▸ j))
      exact (k.2.symm.trans e.2) ▸ path
    exact fun h => h.head e
  have keep (a b : F) (j : J a b) : below a ↔ below b := by
    by_cases eq : a = b
    · rw [eq]
    rcases sub a b eq j with h|h
    · exact step a b h j
    exact (step b a h (sym _ _ j)).symm
  have reach (a : F) (path : ReflTransGen J x a) : below a := by
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact (keep _ _ e).mp ih
  rcases (reach _ (paths x T.root)).cases_head with eq|⟨a,e,_⟩
  · exact ne eq.symm
  exact e.1 rfl

theorem forced_match {T : StrictTree.Tree F} (paths : Connected u z) (t : Full u z T)
    {i j : F} (e : T.adj i j) : contact u z i j := by
  have sym (a b : F) (h : contact u z a b) : contact u z b a := by
    obtain ⟨v,p,q,r⟩ := h
    exact ⟨v,q,p,r.symm⟩
  have force := forced_parent (T := T) paths sym
    (fun a b ne h => (t a b ne).mpr (contact_meets h))
  rcases e with ⟨p,rfl⟩|⟨p,rfl⟩
  · exact force i p
  exact sym _ _ (force j p)

theorem tree_iff [Finite V] (paths : Connected u z) (T : StrictTree.Tree F) :
    Full u z T ↔ TreeTests u z T := by
  have fin (i : F) : (StrictTree.corners u z i).Finite := (Set.toFinite _).image _
  constructor
  · intro h i j ne
    refine ⟨forced_match paths h, fun miss => (gap_iff (fin i) (fin j)).mpr ?_⟩
    exact Classical.byContradiction fun meet => miss ((h i j ne).mpr meet)
  intro h i j ne
  refine ⟨fun edge => contact_meets ((h i j ne).1 edge), ?_⟩
  exact fun meet => Classical.byContradiction fun miss =>
    meet ((gap_iff (fin i) (fin j)).mp ((h i j ne).2 miss))

theorem no_three {T : StrictTree.Tree F} (h : Full u z T) {a b c : F} {q : V2}
    (ha : q ∈ shape u z a) (hb : q ∈ shape u z b) (hc : q ∈ shape u z c) :
    a = b ∨ b = c ∨ c = a := by
  have edge {i j : F} (ne : i ≠ j) (hi : q ∈ shape u z i)
      (hj : q ∈ shape u z j) : T.adj i j :=
    (h i j ne).mpr fun d => Set.disjoint_left.mp d hi hj
  by_contra! bad
  exact (PlaneBranches.tree_triangle (edge bad.1 ha hb) (edge bad.2.1 hb hc)
    (edge bad.2.2 hc ha)).elim bad.1 (fun k => k.elim bad.2.1 bad.2.2)

end VertexDecision.ContactOptions

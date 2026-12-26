import VertexDecision.Branch

noncomputable section
namespace VertexDecision.Trace.Build
open VertexDecision.Array Cap Relation
open scoped Classical

variable {n m : ℕ}

abbrev GridPieces (L : ℕ) := Σ v : Spine.Body L, Pad L designs (node v)
abbrev LatticeEdges (L : ℕ) := Σ v : Spine.Body L, Edge L designs (node v)
abbrev Twigs (Q : Fin m → Equation (Fin n)) := Σ p : Tap Q, Branch p.kind p.left
abbrev Main (Q : Fin m → Equation (Fin n)) := GridPieces (n+3*m) ⊕ Twigs Q
abbrev Edges (Q : Fin m → Equation (Fin n)) :=
  LatticeEdges (n+3*m) ⊕ Twigs Q ⊕ Spine.Hinge (n+3*m)

variable {Q : Fin m → Equation (Fin n)} {L : ℕ}

def Tap.owner (p : Tap Q) : Spine.Body (n+3*m) :=
  ((node_used p.port.owns).mp (Port.support p.use)).choose

theorem Tap.owner_eq (p : Tap Q) : node p.owner = p.port.owns :=
  ((node_used p.port.owns).mp (Port.support p.use)).choose_spec

def Tap.attach (p : Tap Q) : Pad (n+3*m) designs (node p.owner) :=
  ⟨p.port.point 46,by rw [p.owner_eq]; exact Port.end_mem p.use⟩

def Tap.host (p : Tap Q) : GridPieces (n+3*m) := ⟨p.owner,p.attach⟩

def Tap.endAt (Q : Fin m → Equation (Fin n)) (e : Spine.Hinge (n+3*m)) (l : Bool) : Twigs Q :=
  ⟨Tap.tie Q e l,Branch.tie l⟩

theorem Tap.owner_first (Q : Fin m → Equation (Fin n)) (e : Spine.Hinge (n+3*m)) :
    (Tap.tie Q e true).owner = (Spine.graph _).left e :=
  node_unique (((Tap.tie Q e true).owner_eq).trans (pin_used e).2.1)

theorem Tap.owner_second (Q : Fin m → Equation (Fin n)) (e : Spine.Hinge (n+3*m)) :
    (Tap.tie Q e false).owner = (Spine.graph _).right e :=
  node_unique (((Tap.tie Q e false).owner_eq).trans (pin_used e).2.2)

def trunk (e : LatticeEdges L) : GridPieces L :=
  ⟨e.1,(joints L designs (node e.1)).left e.2⟩

def crown (e : LatticeEdges L) : GridPieces L :=
  ⟨e.1,(joints L designs (node e.1)).right e.2⟩

def grow (p : Tap Q) (i : Branch p.kind p.left) : Main Q :=
  match Branch.parent i with
  | none => .inl p.host
  | some j => .inr ⟨p,j⟩

def leftEnd (Q : Fin m → Equation (Fin n)) : Edges Q → Main Q
  | .inl e => .inl (trunk e)
  | .inr (.inl t) => grow t.1 t.2
  | .inr (.inr e) => .inr (Tap.endAt Q e true)

def rightEnd (Q : Fin m → Equation (Fin n)) : Edges Q → Main Q
  | .inl e => .inl (crown e)
  | .inr (.inl t) => .inr t
  | .inr (.inr e) => .inr (Tap.endAt Q e false)

def graph (Q : Fin m → Equation (Fin n)) : Links (Main Q) (Edges Q) :=
  ⟨leftEnd Q,rightEnd Q⟩

abbrev Reach {Q : Fin m → Equation (Fin n)} (u v : Main Q) := ReflTransGen (graph Q).Adj u v

theorem reach_grid (Q : Fin m → Equation (Fin n)) (v : Spine.Body (n+3*m))
    (a b : Pad (n+3*m) designs (node v)) :
    Reach (Q := Q) (.inl ⟨v,a⟩) (.inl ⟨v,b⟩) := by
  let f : Pad (n+3*m) designs (node v) → Main Q := fun x => .inl ⟨v,x⟩
  refine ReflTransGen.lift f ?_ a b ((selected_tree _ _ (node v)).1 a b)
  rintro x y ⟨i,⟨u,w⟩|⟨u,w⟩⟩
  · refine ⟨.inl ⟨v,i⟩,.inl ?_⟩
    simp only [graph,leftEnd,rightEnd,trunk,crown,f,u,w,and_self]
  · refine ⟨.inl ⟨v,i⟩,.inr ?_⟩
    simp only [graph,leftEnd,rightEnd,trunk,crown,f,u,w,and_self]

theorem reach_branch (p : Tap Q) (i : Branch p.kind p.left) :
    Reach (Q := Q) (.inl p.host) (.inr ⟨p,i⟩) := by
  induction i using WellFounded.induction (measure Branch.rank).wf with
  | h i ih =>
    have a : Reach (Q := Q) (grow p i) (.inr ⟨p,i⟩) :=
      .single ((graph Q).edge (.inr (.inl ⟨p,i⟩)))
    unfold grow at a
    cases e : Branch.parent i <;> rw [e] at a
    · exact a
    · exact (ih _ (Branch.child e)).trans a

def stem (L : ℕ) (v : Spine.Body L) : GridPieces L := ⟨v,base L designs (node v)⟩

theorem from_grid {v : Spine.Body (n+3*m)} (u : GridPieces (n+3*m)) (e : v = u.1) :
    Reach (Q := Q) (.inl (stem _ v)) (.inl u) := by
  subst v; exact reach_grid _ _ _ _

theorem follows (Q : Fin m → Equation (Fin n)) (e : Spine.Hinge (n+3*m)) :
    Reach (Q := Q) (.inl (stem _ ((Spine.graph _).left e)))
      (.inl (stem _ ((Spine.graph _).right e))) := by
  have endpoint (l : Bool) : Reach (Q := Q) (.inl (Tap.tie Q e l).host) (.inr (Tap.endAt Q e l)) :=
    reach_branch _ _
  have a := (from_grid (Q := Q) _ (Tap.owner_first Q e).symm).trans (endpoint true)
  have b := (from_grid (Q := Q) _ (Tap.owner_second Q e).symm).trans (endpoint false)
  exact (a.tail ((graph Q).edge (.inr (.inr e)))).trans ((graph Q).reverse b)

theorem reach_stem (Q : Fin m → Equation (Fin n)) (u v : Spine.Body (n+3*m)) :
    Reach (Q := Q) (.inl (stem _ u)) (.inl (stem _ v)) := by
  induction (Spine.tree _).1 u v with
  | refl => exact .refl
  | tail _ d ih =>
    rcases d with ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ih.trans (follows Q e)
    · exact ih.trans ((graph Q).reverse (follows Q e))

theorem connected (Q : Fin m → Equation (Fin n)) : (graph Q).Connected := by
  have connect (u : Main Q) : ∃ v, Reach (Q := Q) (.inl (stem _ v)) u := by
    rcases u with a|⟨p,i⟩
    · exact ⟨_,from_grid a rfl⟩
    · exact ⟨_,(from_grid _ rfl).trans (reach_branch p i)⟩
  intro u v
  obtain ⟨a,h⟩ := connect u
  obtain ⟨b,g⟩ := connect v
  exact ((graph Q).reverse h).trans ((reach_stem Q a b).trans g)

theorem lattice_count (L : ℕ) :
    Fintype.card (LatticeEdges L) + Fintype.card (Spine.Body L) = Fintype.card (GridPieces L) := by
  have h (v : Spine.Body L) := card_nonroot (base L designs (node v))
  simp only [LatticeEdges,GridPieces,Edge,Fintype.card_sigma,← h]
  simp [Finset.sum_add_distrib]

theorem tree (Q : Fin m → Equation (Fin n)) : (graph Q).Tree := by
  apply (graph Q).tree (connected Q)
  unfold Main Edges
  rw [Fintype.card_sum,Fintype.card_sum]
  conv_rhs => rw [Fintype.card_sum]
  have h := lattice_count (n+3*m)
  have i := Spine.counts (n+3*m)
  omega

end VertexDecision.Trace.Build

import VertexDecision.Mesh

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Relation Patch
open scoped Classical

variable {V T P : Type} {r : T} (L : Outline V T P) (special : P)
variable (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool)

abbrev MeshNode (V P : Type) (sel : Nonroot r → Fin 3) := Piece P sel ⊕ Vertex V P sel

def meshWalk (x : Vertex V P sel) :=
  ReflTransGen (linkEdges (L.holds special sel order) (L.edge special sel order) x)

theorem return_walk {x : Vertex V P sel} {a b : MeshNode V P sel}
    (h : L.meshWalk special sel order x a b) : L.meshWalk special sel order x b a := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    apply ReflTransGen.head _ ih
    cases a <;> cases b <;> exact e

theorem via_edge {x y : Vertex V P sel} (e : L.edge special sel order x y)
    {f g : Piece P sel} (p : L.Touch special sel order x y f)
    (q : L.Touch special sel order x y g) :
    L.meshWalk special sel order x (.inl f) (.inl g) := by
  have h : L.meshWalk special sel order x (.inl f) (.inr y) := .single ⟨p.1,e,p.2⟩
  exact ReflTransGen.tail h ⟨q.1,e,q.2⟩

theorem same_parent {f g : Piece P sel} {x : Vertex V P sel}
    (a : L.holds special sel order f x) (b : L.holds special sel order g x)
    (eq : source sel f = source sel g) :
    L.meshWalk special sel order x (.inl f) (.inl g) := by
  rcases g with j|⟨l,c⟩
  · rw [source_intact sel eq]
    exact ReflTransGen.refl
  · obtain ⟨k,rfl⟩ := source_cell sel (c := c) eq
    by_cases ne : k = l
    · subst l
      exact ReflTransGen.refl
    obtain ⟨p,hp,rfl⟩ := a
    have hl := (L.for_cell special sel order l c p).mp b
    obtain ⟨q,hq,hq',st⟩ := adjacent_pieces k l ne p hp hl
    apply L.via_edge special sel order (y := L.stamp special sel order c q)
    · exact .inr ⟨k,c,p,q,st,rfl,rfl⟩
    · exact ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
    · exact ⟨b,⟨q,hq',rfl⟩⟩

def realizes (x : Corner V T P) : Node V T P → MeshNode V P sel → Prop
  | .inl i, .inl f => source sel f = i ∧ L.holds special sel order f (corner x)
  | .inr y, .inr z => corner y = z
  | _, _ => False

theorem local_walk {x : Corner V T P} {a : Node V T P} {p q : MeshNode V P sel}
    (hp : L.realizes special sel order x a p) (hq : L.realizes special sel order x a q) :
    L.meshWalk special sel order (corner x) p q := by
  cases a <;> cases p <;> cases q <;> simp only [realizes] at hp hq
  · exact L.same_parent special sel order hp.2 hq.2 (hp.1.trans hq.1.symm)
  · rw [← hp,← hq]
    exact ReflTransGen.refl

theorem to_neighbor {x y : Corner V T P} {i : Raw T P}
    (a : L.uses special i x) (e : L.adjacent special x y) (b : L.uses special i y) :
    ∃ f, L.realizes special sel order x (.inl i) (.inl f) ∧
      L.meshWalk special sel order (corner x) (.inl f) (.inr (corner y)) := by
  obtain ⟨j,ej⟩ := e
  have ne := ((L.face_edges special j x y).mp ej).1
  obtain ⟨f,⟨eq,hx,hy⟩,_⟩ := L.lift_edge special sel order i x y ne a b
  exact ⟨f,⟨eq,hx⟩,ReflTransGen.single ⟨hx,.inl ⟨x,y,⟨j,ej⟩,rfl,rfl⟩,hy⟩⟩

theorem bridge_edge {x : Corner V T P} {a b : Node V T P}
    (e : linkEdges (L.uses special) (L.adjacent special) x a b) :
    ∃ u v, L.realizes special sel order x a u ∧ L.realizes special sel order x b v ∧
      L.meshWalk special sel order (corner x) u v := by
  cases a with
  | inl i =>
    cases b with
    | inl _ => exact False.elim e
    | inr y =>
      change L.uses special i x ∧ L.adjacent special x y ∧ L.uses special i y at e
      obtain ⟨f,hf,path⟩ := L.to_neighbor special sel order e.1 e.2.1 e.2.2
      exact ⟨.inl f,.inr (corner y),hf,rfl,path⟩
  | inr y =>
    cases b with
    | inr _ => exact False.elim e
    | inl i =>
      change L.uses special i x ∧ L.adjacent special x y ∧ L.uses special i y at e
      obtain ⟨f,hf,path⟩ := L.to_neighbor special sel order e.1 e.2.1 e.2.2
      exact ⟨.inr (corner y),.inl f,rfl,hf,L.return_walk special sel order path⟩

theorem lift_link {x : Corner V T P} {a b : Node V T P} {p q : MeshNode V P sel}
    (path : L.Walk special x a b) (hp : L.realizes special sel order x a p)
    (hq : L.realizes special sel order x b q) :
    L.meshWalk special sel order (corner x) p q := by
  induction path generalizing q with
  | refl => exact L.local_walk special sel order hp hq
  | tail _ e ih =>
    obtain ⟨u,v,r,s,mid⟩ := L.bridge_edge special sel order e
    exact ReflTransGen.trans (ih r) (ReflTransGen.trans mid (L.local_walk special sel order s hq))

theorem reduce_node {x : Vertex V P sel} {a : MeshNode V P sel}
    (ha : linkNodes (L.holds special sel order) (L.edge special sel order) x a) :
    ∃ f, L.holds special sel order f x ∧ L.meshWalk special sel order x (.inl f) a := by
  cases a with
  | inl f => exact ⟨f,ha,ReflTransGen.refl⟩
  | inr y =>
    change L.edge special sel order x y at ha
    have t : ∃ f, L.Touch special sel order x y f := by
      rcases L.mesh_counts special sel order ha with ⟨f,h,_⟩|⟨f,g,_,h⟩
      · exact ⟨f,h⟩
      · exact ⟨f,(h f).mpr (.inl rfl)⟩
    obtain ⟨f,hx,hy⟩ := t
    exact ⟨f,hx,ReflTransGen.single ⟨hx,ha,hy⟩⟩

variable [Fintype T] [Fintype P]
variable (count : Fintype.card T + 2 = Fintype.card (Option P))

include count

theorem old_link {x : Corner V T P} {f g : Piece P sel}
    (a : L.holds special sel order f (corner x)) (b : L.holds special sel order g (corner x)) :
    L.meshWalk special sel order (corner x) (.inl f) (.inl g) := by
  have path := L.roof_links special count x (.inl (source sel f)) (.inl (source sel g))
    (L.project special sel order a) (L.project special sel order b)
  exact L.lift_link special sel order path ⟨rfl,a⟩ ⟨rfl,b⟩

theorem links_faces {x : Vertex V P sel} {f g : Piece P sel}
    (a : L.holds special sel order f x) (b : L.holds special sel order g x) :
    L.meshWalk special sel order x (.inl f) (.inl g) := by
  have byMark {m : Row} {i : Ordinary P sel} {t : Fin 3}
      (eq : x = .inr (t,Patch.tag m i)) : source sel f = source sel g := by
    subst x
    exact (L.only_cell special sel order a).trans (L.only_cell special sel order b).symm
  rcases x with v|⟨t,d⟩
  · exact L.old_link special sel order count (x := .inl v) a b
  · rcases d with ((d|(i|i|i))|(i|i))
    · exact L.old_link special sel order count (x := .inr (t,d)) a b
    · exact L.same_parent special sel order a b (byMark (m := 0) (i := i) rfl)
    · exact L.same_parent special sel order a b (byMark (m := 1) (i := i) rfl)
    · exact L.same_parent special sel order a b (byMark (m := 2) (i := i) rfl)
    · exact L.same_parent special sel order a b (byMark (m := 3) (i := i) rfl)
    · exact L.same_parent special sel order a b (byMark (m := 4) (i := i) rfl)

theorem mesh_links (x : Vertex V P sel) (a b : MeshNode V P sel)
    (ha : linkNodes (L.holds special sel order) (L.edge special sel order) x a)
    (hb : linkNodes (L.holds special sel order) (L.edge special sel order) x b) :
    ReflTransGen (linkEdges (L.holds special sel order) (L.edge special sel order) x) a b := by
  obtain ⟨f,hf,p⟩ := L.reduce_node special sel order ha
  obtain ⟨g,hg,q⟩ := L.reduce_node special sel order hb
  exact ReflTransGen.trans (L.return_walk special sel order p)
    (ReflTransGen.trans (L.links_faces special sel order count hf hg) q)

end VertexDecision.Cap.Outline

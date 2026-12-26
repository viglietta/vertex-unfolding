import VertexDecision.DiskMap

noncomputable section
namespace VertexDecision.Glue
open Flare Relation
open DiskSection (Index)
open DiskMap (Panel)

abbrev Vertex (V D : Type) := V ⊕ D × Option Index
abbrev Piece (F D : Type) := F ⊕ D × Panel
abbrev Node (F V D : Type) := Piece F D ⊕ Vertex V D

variable {V F D : Type}
variable (rim : D → Fin 3 → V) (inc : F → V → Prop) (adj : V → V → Prop)

def place (d : D) : DiskMap.Pt → Vertex V D
  | .inl k => .inl (rim d k)
  | .inr i => .inr (d,i)

def uses : Piece F D → Vertex V D → Prop
  | .inl f, .inl v => inc f v
  | .inl _, .inr _ => False
  | .inr (d,g), x => ∃ q, DiskMap.has g q ∧ place rim d q = x

def edge (x y : Vertex V D) :=
  (∃ u v, adj u v ∧ Sum.inl u = x ∧ Sum.inl v = y) ∨
   ∃ d u v, DiskMap.edge u v ∧ place rim d u = x ∧ place rim d v = y

def old : F ⊕ V → Node F V D
  | .inl f => .inl (.inl f)
  | .inr v => .inr (.inl v)

def added (d : D) : DiskMap.Node → Node F V D
  | .inl g => .inl (.inr (d,g))
  | .inr q => .inr (place rim d q)

def walk (x : Vertex V D) := ReflTransGen (linkEdges (uses rim inc) (edge rim adj) x)

theorem backward {x : Vertex V D} {u v : Node F V D} (h : walk rim inc adj x u v) :
    walk rim inc adj x v u := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    apply ReflTransGen.head _ ih
    cases a <;> cases b <;> exact e

theorem old_lift {x : V} {u v : F ⊕ V} (h : ReflTransGen (linkEdges inc adj x) u v) :
    walk rim inc adj (.inl x) (old u) (old v) := by
  refine ReflTransGen.lift (p := linkEdges (uses rim inc) (edge rim adj) (.inl x)) old ?_ _ _ h
  rintro (f|y) (g|z) e <;> simp only [linkEdges] at e
  · exact ⟨e.1,.inl ⟨_,_,e.2.1,rfl,rfl⟩,e.2.2⟩
  · exact ⟨e.1,.inl ⟨_,_,e.2.1,rfl,rfl⟩,e.2.2⟩

theorem disk_lift (d : D) {x : DiskMap.Pt} {u v : DiskMap.Node}
    (h : DiskMap.walk x u v) :
    walk rim inc adj (place rim d x) (added rim d u) (added rim d v) := by
  refine ReflTransGen.lift (p := linkEdges (uses rim inc) (edge rim adj) (place rim d x))
    (added rim d) ?_ _ _ h
  rintro (f|y) (g|z) e <;> simp only [linkEdges] at e
  · exact ⟨⟨_,e.1,rfl⟩,.inr ⟨d,_,_,e.2.1,rfl,rfl⟩,⟨_,e.2.2,rfl⟩⟩
  · exact ⟨⟨_,e.1,rfl⟩,.inr ⟨d,_,_,e.2.1,rfl,rfl⟩,⟨_,e.2.2,rfl⟩⟩

theorem active {x : Vertex V D} {a : Node F V D}
    (h : linkNodes (uses rim inc) (edge rim adj) x a) :
    (∃ v u, Sum.inl v = x ∧ old u = a ∧ linkNodes inc adj v u) ∨
    (∃ d p q, place rim d p = x ∧ added rim d q = a ∧
      linkNodes DiskMap.has DiskMap.edge p q) := by
  rcases a with (f|⟨d,g⟩)|y
  · cases x with
    | inl v => exact .inl ⟨v,.inl f,rfl,rfl,h⟩
    | inr _ => exact False.elim h
  · obtain ⟨p,hp,e⟩ := h
    exact .inr ⟨d,p,.inl g,e,rfl,hp⟩
  · rcases h with ⟨v,u,e,rfl,rfl⟩|⟨d,p,q,e,rfl,rfl⟩
    · exact .inl ⟨v,.inr u,rfl,rfl,e⟩
    · exact .inr ⟨d,p,.inr q,rfl,rfl,e⟩

def Anchored := ∀ d k, ∃ l, k ≠ l ∧ adj (rim d k) (rim d l)

theorem old_access (h : Anchored rim adj) {v : V} {a : Node F V D}
    (ha : linkNodes (uses rim inc) (edge rim adj) (.inl v) a) :
    ∃ u, linkNodes inc adj v u ∧ walk rim inc adj (.inl v) (old u) a := by
  rcases active rim inc adj ha with ⟨w,u,ev,rfl,p⟩|⟨d,k|i,q,ev,rfl,p⟩
  · cases ev
    exact ⟨u,p,ReflTransGen.refl⟩
  · cases ev
    obtain ⟨l,hk,e⟩ := h d k
    refine ⟨.inr (rim d l),e,?_⟩
    exact disk_lift rim inc adj d
      (DiskMap.links (.inl k) (.inr (.inl l)) q (.inl (.boundary k l hk)) p)
  · cases ev

theorem new_access {d : D} {i : Option Index} {a : Node F V D}
    (ha : linkNodes (uses rim inc) (edge rim adj) (.inr (d,i)) a) :
    ∃ q, added rim d q = a ∧ linkNodes DiskMap.has DiskMap.edge (.inr i) q := by
  rcases active rim inc adj ha with ⟨_,_,ev,_⟩|⟨d',k|j,q,ev,rfl,p⟩
  · cases ev
  · cases ev
  · cases ev
    exact ⟨q,rfl,p⟩

theorem links (h : Anchored rim adj)
    (before : ∀ x a b, linkNodes inc adj x a → linkNodes inc adj x b →
      ReflTransGen (linkEdges inc adj x) a b)
    (x : Vertex V D) (a b : Node F V D)
    (ha : linkNodes (uses rim inc) (edge rim adj) x a)
    (hb : linkNodes (uses rim inc) (edge rim adj) x b) :
    ReflTransGen (linkEdges (uses rim inc) (edge rim adj) x) a b := by
  rcases x with v|⟨d,i⟩
  · obtain ⟨u,hu,pu⟩ := old_access rim inc adj h ha
    obtain ⟨w,hw,pw⟩ := old_access rim inc adj h hb
    exact ReflTransGen.trans (backward rim inc adj pu)
      (ReflTransGen.trans (old_lift rim inc adj (before v u w hu hw)) pw)
  · obtain ⟨u,rfl,hu⟩ := new_access rim inc adj ha
    obtain ⟨w,rfl,hw⟩ := new_access rim inc adj hb
    exact disk_lift rim inc adj d (DiskMap.links (.inr i) u w hu hw)

def Disjoint := ∀ d i e j, rim d i = rim e j → d = e ∧ i = j

def Free := ∀ d i j, i ≠ j → ∀ f g, inc f (rim d i) → inc f (rim d j) →
  inc g (rim d i) → inc g (rim d j) → f = g

def onBoth {A B : Type} (u : A → B → Prop) (x y : B) (f : A) := u f x ∧ u f y

def counts {A : Type} (u : A → Prop) := (∃! f, u f) ∨ ExactlyTwo u

theorem disjoint_places (h : Disjoint rim) {d e : D} {u v : DiskMap.Pt}
    (k : place rim d u = place rim e v) : d = e ∧ u = v := by
  cases u <;> cases v <;> simp only [place,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at k ⊢
  · exact h _ _ _ _ k
  · contradiction
  · contradiction
  · exact k

theorem placed_same (h : Disjoint rim) (d : D) (u : DiskMap.Pt) (f : Panel) :
    uses rim inc (.inr (d,f)) (place rim d u) ↔ DiskMap.has f u := by
  constructor
  · rintro ⟨v,p,e⟩
    exact (disjoint_places rim h e).2 ▸ p
  · exact fun a => ⟨u,a,rfl⟩

theorem placed_both (h : Disjoint rim) (d : D) (u v : DiskMap.Pt) (f : Panel) :
    onBoth (uses rim inc) (place rim d u) (place rim d v) (.inr (d,f)) ↔
      DiskMap.touches u v f :=
  and_congr (placed_same rim inc h d u f) (placed_same rim inc h d v f)

theorem from_disk (h : Disjoint rim) {d : D} {u v : DiskMap.Pt} {e : D} {f : Panel}
    (a : onBoth (uses rim inc) (place rim d u) (place rim d v) (.inr (e,f))) :
    e = d ∧ DiskMap.touches u v f := by
  obtain ⟨q,_,eq⟩ := a.1
  obtain rfl := (disjoint_places rim h eq).1
  exact ⟨rfl,(placed_both rim inc h _ _ _ _).mp a⟩

theorem boundary_count (h : Disjoint rim) (free : Free rim inc) (d : D)
    {i j : Fin 3} (ne : i ≠ j) :
    let face := onBoth (uses rim inc) (.inl (rim d i)) (.inl (rim d j))
    ((∃ f, onBoth inc (rim d i) (rim d j) f) ∧ ExactlyTwo face) ∨
      ((¬∃ f, onBoth inc (rim d i) (rim d j) f) ∧ ∃! f, face f) := by
  classical
  let t := onBoth (uses rim inc) (.inl (rim d i)) (.inl (rim d j))
  obtain ⟨s,hs,only⟩ := DiskMap.rim_count ne
  have hit : t (.inr (d,s)) := (placed_both rim inc h d _ _ s).mpr hs
  have unique (e : D) (g : Panel) (a : t (.inr (e,g))) : e = d ∧ g = s := by
    obtain ⟨u,v⟩ := from_disk rim inc h (d := d) (u := .inl i) (v := .inl j) a
    exact ⟨u,only g v⟩
  by_cases old : ∃ f, onBoth inc (rim d i) (rim d j) f
  · refine .inl ⟨old,?_⟩
    obtain ⟨f,fo⟩ := old
    refine ⟨.inl f,.inr (d,s),by simp,?_⟩
    intro g
    constructor
    · intro hg
      rcases g with g|⟨e,g⟩
      · exact .inl (congrArg Sum.inl (free d i j ne g f hg.1 hg.2 fo.1 fo.2))
      · have q := unique e g hg
        exact .inr (congrArg Sum.inr (Prod.ext q.1 q.2))
    · rintro (rfl|rfl)
      · exact fo
      · exact hit
  · refine .inr ⟨old,.inr (d,s),hit,?_⟩
    rintro (f|⟨e,g⟩) hg
    · exact (old ⟨f,hg⟩).elim
    · have q := unique e g hg
      exact congrArg Sum.inr (Prod.ext q.1 q.2)

theorem disk_internal (h : Disjoint rim) (d : D) {u v : DiskMap.Pt}
    (a : ExactlyTwo (DiskMap.touches u v))
    (away : (∃ i, u = .inr i) ∨ (∃ i, v = .inr i)) :
    ExactlyTwo (onBoth (uses rim inc) (place rim d u) (place rim d v)) := by
  obtain ⟨f,g,ne,t⟩ := a
  refine ⟨.inr (d,f),.inr (d,g),fun eq => ne (Prod.mk.inj (Sum.inr.inj eq)).2,?_⟩
  intro p
  constructor
  · intro hp
    rcases p with i|⟨e,k⟩
    · rcases away with ⟨q,rfl⟩|⟨q,rfl⟩
      · exact False.elim hp.1
      · exact False.elim hp.2
    · obtain ⟨rfl,hk⟩ := from_disk rim inc h hp
      rcases (t k).mp hk with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
  · rintro (rfl|rfl)
    · exact (placed_both rim inc h _ _ _ _).mpr ((t f).mpr (.inl rfl))
    · exact (placed_both rim inc h _ _ _ _).mpr ((t g).mpr (.inr rfl))

theorem counts_symm {A B : Type} {u : A → B → Prop} {x y : B} :
    counts (onBoth u x y) ↔ counts (onBoth u y x) := by
  rw [show onBoth u x y = onBoth u y x from funext fun _ => propext and_comm]

theorem disk_count (h : Disjoint rim) (free : Free rim inc) (d : D)
    {u v : DiskMap.Pt} (e : DiskMap.edge u v) :
    counts (onBoth (uses rim inc) (place rim d u) (place rim d v)) := by
  have one {p q : DiskMap.Pt} (a : DiskMap.Arc p q) :
      counts (onBoth (uses rim inc) (place rim d p) (place rim d q)) := by
    cases a with
    | boundary i j ne =>
      rcases boundary_count rim inc h free d ne with ⟨_,x⟩|⟨_,x⟩
      · exact .inr x
      · exact .inl x
    | spoke i => exact .inr (disk_internal rim inc h d (DiskMap.spoke_count i) (.inr ⟨_,rfl⟩))
    | ledge i => exact .inr (disk_internal rim inc h d (DiskMap.ledge_count i) (.inl ⟨_,rfl⟩))
    | peak i => exact .inr (disk_internal rim inc h d (DiskMap.peak_count i) (.inl ⟨_,rfl⟩))
  rcases e with e|e
  · exact one e
  · exact counts_symm.mpr (one e)

theorem multiplicities (h : Disjoint rim) (free : Free rim inc)
    (simple : ∀ x, ¬adj x x)
    (old_counts : ∀ x y, adj x y → counts (onBoth inc x y))
    {x y : Vertex V D} (e : edge rim adj x y) : counts (onBoth (uses rim inc) x y) := by
  classical
  rcases e with ⟨x,y,e,rfl,rfl⟩|⟨d,u,v,e,rfl,rfl⟩
  · by_cases cover : ∃ d i j, rim d i = x ∧ rim d j = y
    · obtain ⟨d,i,j,rfl,rfl⟩ := cover
      have ne : i ≠ j := fun eq => simple _ (eq ▸ e)
      exact disk_count rim inc h free d (.inl (.boundary i j ne))
    have orig (f : Piece F D) (a : onBoth (uses rim inc) (.inl x) (.inl y) f) :
        ∃ g, f = .inl g ∧ onBoth inc x y g := by
      rcases f with f|⟨d,g⟩
      · exact ⟨_,rfl,a⟩
      obtain ⟨i|t,_,ex⟩ := a.1
      · obtain ⟨j|t,_,ey⟩ := a.2
        · exact (cover ⟨d,i,j,Sum.inl.inj ex,Sum.inl.inj ey⟩).elim
        · cases ey
      · cases ex
    rcases old_counts x y e with ⟨f,hf,uf⟩|⟨f,g,ne,own⟩
    · refine .inl ⟨.inl f,hf,?_⟩
      intro k hk
      obtain ⟨l,rfl,p⟩ := orig k hk
      exact congrArg Sum.inl (uf l p)
    · refine .inr ⟨.inl f,.inl g,Sum.inl_injective.ne ne,?_⟩
      intro k
      constructor
      · intro q
        obtain ⟨l,rfl,p⟩ := orig k q
        rcases (own l).mp p with rfl|rfl
        · exact .inl rfl
        · exact .inr rfl
      · rintro (rfl|rfl)
        · exact (own f).mpr (.inl rfl)
        · exact (own g).mpr (.inr rfl)
  · exact disk_count rim inc h free d e

end VertexDecision.Glue

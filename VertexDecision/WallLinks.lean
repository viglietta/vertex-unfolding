import VertexDecision.Walls

noncomputable section
namespace VertexDecision.Walls
open Flare Relation

variable {W V B F U : Type} {σ : W ≃ W} (A : Deck σ V F) (C : Base σ B U)

def walk (x : Vertex V B) :=
  ReflTransGen (linkEdges (uses A C) (edge A C) x)

def wall (w : W) : Face F U W := .inr (.inr w)
def plate (u : U) : Face F U W := .inr (.inl u)

theorem reverse {x : Vertex V B} {a b : Node F U W V B} (p : walk A C x a b) :
    walk A C x b a := by
  induction p with
  | refl => exact .refl
  | @tail a b _ e ih =>
    apply ReflTransGen.head _ ih
    cases a <;> cases b <;> exact e

theorem via {x y : Vertex V B} {f g : Face F U W} (e : edge A C x y)
    (p : uses A C f x ∧ uses A C f y) (q : uses A C g x ∧ uses A C g y) :
    walk A C x (.inl f) (.inl g) := by
  have a : walk A C x (.inl f) (.inr y) := ReflTransGen.single ⟨p.1,e,p.2⟩
  exact ReflTransGen.tail a ⟨q.1,e,q.2⟩

theorem onto_upper {x : V} {f : Face F U W} (p : uses A C f (.inl x)) :
    ∃ g, A.inc g x ∧ walk A C (.inl x) (.inl f) (.inl (.inl g)) := by
  rcases f with g|u|w
  · exact ⟨g,p,ReflTransGen.refl⟩
  · exact False.elim p
  · obtain ⟨y,hy,e⟩ := A.anchor w x p
    have q : ∃ i, A.inc i x ∧ A.inc i y := by
      rcases A.counts _ _ e with ⟨i,h,_⟩|⟨i,_,_,h⟩
      · exact ⟨i,h⟩
      · exact ⟨i,(h i).mpr (.inl rfl)⟩
    obtain ⟨i,ix,iy⟩ := q
    exact ⟨i,ix,via A C (y := .inl y) e ⟨p,hy⟩ ⟨ix,iy⟩⟩

def up : F ⊕ V → Node F U W V B
  | .inl f => .inl (.inl f)
  | .inr v => .inr (.inl v)

theorem upper_walk (x : V) (f g : F) (p : A.inc f x) (q : A.inc g x) :
    walk A C (.inl x) (.inl (.inl f)) (.inl (.inl g)) := by
  have old := A.links x (.inl f) (.inl g) p q
  refine ReflTransGen.lift (p := linkEdges (uses A C) (edge A C) (.inl x)) up ?_ _ _ old
  rintro (i|a) (j|b) h <;> exact h

theorem upper_links (x : V) (f g : Face F U W) (h : uses A C f (.inl x))
    (q : uses A C g (.inl x)) :
    walk A C (.inl x) (.inl f) (.inl g) := by
  obtain ⟨i,a,p⟩ := onto_upper A C h
  obtain ⟨j,b,r⟩ := onto_upper A C q
  exact ReflTransGen.trans p (ReflTransGen.trans (upper_walk A C x i j a b) (reverse A C r))

theorem visit (w : W) (b : B) (hb : b = C.floor (σ w)) :
    walk A C (.inr b) (.inl (wall w)) (.inl (wall (σ w))) :=
  via A C (y := .inl (A.ridge (σ w))) ⟨_,rfl,hb⟩
    ⟨.inr hb,(A.support _ _).mpr (.inr rfl)⟩ ⟨.inl hb,(A.support _ _).mpr (.inl rfl)⟩

theorem descend {w : W} (h : side σ C.floor w) {u : U}
    (p : C.plate u (C.floor w)) (q : C.plate u (C.floor (σ w))) {b : B}
    (e : feet σ C.floor w b) :
    walk A C (.inr b) (.inl (wall w)) (.inl (plate u)) := by
  rcases e with rfl|rfl
  · exact via A C (y := .inr (C.floor (σ w))) ⟨h,w,.inl rfl,.inr rfl⟩
      ⟨.inl rfl,.inr rfl⟩ ⟨p,q⟩
  · exact via A C (y := .inr (C.floor w)) ⟨Ne.symm h,w,.inr rfl,.inl rfl⟩
      ⟨.inr rfl,.inl rfl⟩ ⟨q,p⟩

theorem onto_base {b : B} {f : Face F U W} (p : uses A C f (.inr b)) :
    ∃ u, C.plate u b ∧ walk A C (.inr b) (.inl f) (.inl (plate u)) := by
  rcases f with i|u|w
  · exact False.elim p
  · exact ⟨u,p,ReflTransGen.refl⟩
  · let good (j : W) := ∃ v, C.plate v b ∧ walk A C (.inr b) (.inl (wall j)) (.inl (plate v))
    have direct (j : W) (h : side σ C.floor j) (a : feet σ C.floor j b) : good j := by
      obtain ⟨v,⟨m,n⟩,_⟩ := C.supported j h
      exact ⟨v,a.elim (fun e => e.symm ▸ m) (fun e => e.symm ▸ n),descend A C h m n a⟩
    have shift (j : W) (conditional : feet σ C.floor (σ j) b → good (σ j))
        (a : feet σ C.floor j b) : good j := by
      by_cases h : side σ C.floor j
      · exact direct j h a
      have e : b = C.floor (σ j) := a.elim (fun e => e.trans (not_not.mp h)) id
      obtain ⟨v,m,t⟩ := conditional (.inl e)
      exact ⟨v,m,ReflTransGen.trans (visit A C j b e) t⟩
    rcases C.short w with h|h|h|h
    · exact direct w h p
    · exact shift w (direct _ h) p
    · exact shift w (shift _ (direct _ h)) p
    · exact shift w (shift _ (shift _ (direct _ h))) p

theorem plate_link (b : B) (u v : U) (p : C.plate u b) (q : C.plate v b) :
    walk A C (.inr b) (.inl (plate u)) (.inl (plate v)) := by
  by_cases eq : u = v
  · subst v
    exact ReflTransGen.refl
  obtain ⟨w,h,k,bw,j⟩ := C.contact u v b eq p q
  let z := σ (σ (σ (σ w)))
  obtain ⟨r,s,t⟩ := C.transitions _ h
  have a := bw.symm
  have a2 := a.trans r
  have a3 := a2.trans s
  have a4 := a3.trans t
  have chain : walk A C (.inr b) (.inl (wall w)) (.inl (wall z)) :=
    ReflTransGen.trans (visit A C w b a)
      (ReflTransGen.trans (visit A C _ b a2)
        (ReflTransGen.trans (visit A C _ b a3) (visit A C _ b a4)))
  have bridge (i j : U) (ip : C.plate i b) (jp : C.plate j b)
      (x : C.plate i (C.floor w)) (y : C.plate j (C.floor (σ z))) :
      walk A C (.inr b) (.inl (plate i)) (.inl (plate j)) := by
    have first := descend A C h x (a ▸ ip) (.inr a)
    have last := descend A C k (a4 ▸ jp) y (.inl a4)
    exact ReflTransGen.trans (reverse A C first) (ReflTransGen.trans chain last)
  rcases j with ⟨x,y⟩|⟨x,y⟩
  · exact bridge u v p q x y
  · exact reverse A C (bridge v u q p x y)

theorem lower_links (b : B) (f g : Face F U W) (h : uses A C f (.inr b))
    (q : uses A C g (.inr b)) :
    walk A C (.inr b) (.inl f) (.inl g) := by
  obtain ⟨i,a,p⟩ := onto_base A C h
  obtain ⟨j,k,r⟩ := onto_base A C q
  exact ReflTransGen.trans p (ReflTransGen.trans (plate_link A C b i j a k) (reverse A C r))

theorem from_face (x : Vertex V B) (a : Node F U W V B) (h : linkNodes (uses A C) (edge A C) x a) :
    ∃ f, uses A C f x ∧ walk A C x (.inl f) a := by
  cases a with
  | inl f => exact ⟨f,h,ReflTransGen.refl⟩
  | inr y =>
    obtain ⟨f,_,_,p⟩ := closed A C x y h
    obtain ⟨fx,fy⟩ := (p f).mpr (.inl rfl)
    exact ⟨f,fx,ReflTransGen.single ⟨fx,h,fy⟩⟩

theorem links (x : Vertex V B) (a b : Node F U W V B)
    (ha : linkNodes (uses A C) (edge A C) x a) (hb : linkNodes (uses A C) (edge A C) x b) :
    ReflTransGen (linkEdges (uses A C) (edge A C) x) a b := by
  obtain ⟨f,h,p⟩ := from_face A C x a ha
  obtain ⟨g,k,q⟩ := from_face A C x b hb
  have mid : walk A C x (.inl f) (.inl g) := by
    cases x
    · exact upper_links A C _ f g h k
    · exact lower_links A C _ f g h k
  exact ReflTransGen.trans (reverse A C p) (ReflTransGen.trans mid q)

end VertexDecision.Walls

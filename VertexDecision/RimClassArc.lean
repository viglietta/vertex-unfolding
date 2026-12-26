import VertexDecision.RimPrefix

noncomputable section
namespace VertexDecision.Rim
open Flare Relation DiskSection.Seats
open scoped Classical

variable {X : Type} {R : X → X → Prop}

def InArc (p q x : ℕ) : Prop := min p q < x ∧ x < max p q

theorem Tour.rank_unique (t : Tour R) {x y : X} (hx : ReflTransGen R (t.f 0) x)
    (e : t.rank x = t.rank y) : x = y := by
  obtain ⟨h,g⟩ := t.reaches hx
  have k : ∃ i, i ≤ t.m ∧ t.f i = y := by
    by_contra refute
    rw [e,rank,dite_eq_right refute] at h
    omega
  obtain ⟨i,b,rfl⟩ := k
  rw [t.at_rank b] at e
  exact g.symm.trans (congrArg t.f e)

theorem Tour.stay (t : Tour R) {x y p q : X}
    (hx : ReflTransGen R (t.f 0) x) (hp : ReflTransGen R (t.f 0) p)
    (hq : ReflTransGen R (t.f 0) q) (go : Bypass R x y p q)
    (start : InArc (t.rank p) (t.rank q) (t.rank x)) :
    InArc (t.rank p) (t.rank q) (t.rank y) := by
  have xp := (t.reaches hp).1
  have xq := (t.reaches hq).1
  unfold Bypass at go
  induction go with
  | refl => exact start
  | @tail a b path e ih =>
    have walk : ReflTransGen R (t.f 0) a :=
      hx.trans (ReflTransGen.mono (fun _ _ h => h.1) _ _ path)
    have nb : t.rank b ≠ t.rank p := fun eq =>
      e.2.2.2.1 (t.rank_unique (walk.tail e.1) eq)
    have nq : t.rank b ≠ t.rank q := fun eq =>
      e.2.2.2.2 (t.rank_unique (walk.tail e.1) eq)
    have m : R (t.f (t.rank a)) b := by rw [(t.reaches walk).2]; exact e.1
    unfold InArc at ih ⊢
    rcases t.path.middle t.regular (by omega) (by omega) m with g|g
    · have r := (congrArg t.rank g).trans (t.at_rank (by omega))
      omega
    · have r := (congrArg t.rank g).trans (t.at_rank (by omega))
      omega

theorem Tour.no_weave (t : Tour R) {x y p q : X}
    (hx : ReflTransGen R (t.f 0) x) (hy : ReflTransGen R (t.f 0) y)
    (hp : ReflTransGen R (t.f 0) p) (hq : ReflTransGen R (t.f 0) q)
    (go : Bypass R x y p q) : ¬interlace (t.rank x) (t.rank y) (t.rank p) (t.rank q) := by
  have a := t.stay hx hp hq go
  have b := t.stay hy hp hq (go.reverse t.regular.both)
  unfold InArc at a b
  unfold interlace
  omega

def Same (J : X → X → Prop) : X → X → Prop :=
  ReflTransGen (fun a b => J a b ∨ J b a)

variable {J : X → X → Prop} {x y a b : X}

theorem Same.flip (e : Same J x y) : Same J y x := by
  unfold Same at *
  induction e with
  | refl => exact .refl
  | tail _ u ih => exact ih.head u.symm

theorem Same.chain (e : Same J x y) (f : Same J y a) : Same J x a :=
  ReflTransGen.trans e f

theorem Same.equivalence (J : X → X → Prop) : Equivalence (Same J) :=
  ⟨fun _ => .refl,fun h => h.flip,fun h k => h.chain k⟩

theorem interlace_sides {x y p q : ℕ} (h : interlace x y p q) :
    (x < min p q ∧ InArc p q y) ∨ (y < min p q ∧ InArc p q x) ∨
    (max p q < x ∧ InArc p q y) ∨ (max p q < y ∧ InArc p q x) := by
  unfold interlace at h
  unfold InArc
  rcases le_total x y with e|e
  · rw [min_eq_left e,max_eq_right e] at h
    exact h.imp_right (fun g => .inr (.inr ⟨g.2.2,g.1,g.2.1⟩))
  rw [min_eq_right e,max_eq_left e] at h
  rcases h with g|g
  · exact .inr (.inl g)
  exact .inr (.inr (.inl ⟨g.2.2,g.1,g.2.1⟩))

theorem interlace_reverse {x y p q : ℕ} (h : interlace x y p q) : interlace y x p q := by
  unfold interlace
  rw [min_comm y x,max_comm y x]
  exact h

private theorem interlace_left {x y p q : ℕ} (lo : x < min p q) (mid : InArc p q y) :
    interlace x y p q := by
  have h := lo.trans mid.1
  unfold interlace
  rw [min_eq_left h.le,max_eq_right h.le]
  exact .inl ⟨lo,mid⟩

private theorem interlace_right {x y p q : ℕ} (hi : max p q < x) (mid : InArc p q y) :
    interlace x y p q := by
  have h := mid.2.trans hi
  unfold interlace
  rw [min_eq_right h.le,max_eq_left h.le]
  exact .inr ⟨mid.1,mid.2,hi⟩

theorem split_interlace {x y p q k : ℕ} (kp : k ≠ p) (kq : k ≠ q)
    (h : interlace x y p q) : interlace x k p q ∨ interlace k y p q := by
  have outer {u} (e : InArc p q u) (n : ¬InArc p q k) : interlace k u p q := by
    unfold InArc at n
    rcases (show k < min p q ∨ max p q < k from by omega) with lo|hi
    · exact interlace_left lo e
    exact interlace_right hi e
  have mid := interlace_sides h
  by_cases e : InArc p q k
  · rcases mid with u|u|u|u
    · exact .inl (interlace_left u.1 e)
    · exact .inr (interlace_reverse (interlace_left u.1 e))
    · exact .inl (interlace_right u.1 e)
    · exact .inr (interlace_reverse (interlace_right u.1 e))
  rcases mid with u|u|u|u
  · exact .inr (outer u.2 e)
  · exact .inl (interlace_reverse (outer u.2 e))
  · exact .inr (outer u.2 e)
  · exact .inl (interlace_reverse (outer u.2 e))

variable (n : X → ℕ) (uniq : ∀ x y, J x y ∨ J y x → ∀ z, n x = n z → x = z)

include uniq in
theorem find_pair (e : Same J x y) (xa : ¬Same J x a) (xb : ¬Same J x b)
    (bad : interlace (n x) (n y) (n a) (n b)) :
    ∃ i j, J i j ∧ Same J x i ∧ Same J x j ∧ interlace (n i) (n j) (n a) (n b) := by
  unfold Same at e
  induction e with
  | refl => unfold interlace at bad; omega
  | @tail u v path step ih =>
    have ua : n u ≠ n a := fun eq => xa ((uniq u v step a eq) ▸ path)
    have ub : n u ≠ n b := fun eq => xb ((uniq u v step b eq) ▸ path)
    rcases split_interlace ua ub bad with old|last
    · exact ih old
    have endAt : Same J x v := path.tail step
    rcases step with j|j
    · exact ⟨u,v,j,path,endAt,last⟩
    · exact ⟨v,u,j,endAt,path,interlace_reverse last⟩

include uniq in
theorem classes_clear (clean : ∀ f g p q, J f g → J p q → f ≠ p → f ≠ q → g ≠ p → g ≠ q →
    ¬interlace (n f) (n g) (n p) (n q))
    (e : Same J x y) (u : Same J a b) (diff : ¬Same J x a) :
    ¬interlace (n x) (n y) (n a) (n b) := by
  intro w
  have xb : ¬Same J x b := fun t => diff (t.chain u.flip)
  obtain ⟨i,j,k,m,s,bad⟩ := find_pair n uniq e diff xb w
  have diff' {z} (f : Same J x z) (l : Same J a z) : False :=
    diff (f.chain l.flip)
  have turn : interlace (n a) (n b) (n i) (n j) := bad.symm
  obtain ⟨p,q,r,g,v,w⟩ := find_pair n uniq u (diff' m) (diff' s) turn
  exact clean p q i j r k (fun h => diff' m (h ▸ g)) (fun h => diff' s (h ▸ g))
    (fun h => diff' m (h ▸ v)) (fun h => diff' s (h ▸ v)) w

end VertexDecision.Rim

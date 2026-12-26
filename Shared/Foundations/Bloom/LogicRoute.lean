import Bloom.LogicDecode

namespace Bloom.Logic
variable {m : Nat} {A : Type} {t : Test m A} {b c : State m A}

abbrev Same (t : Test m A) (b c : State m A) := Count (Edit t) toll b c 0

theorem Flip.symm {I : Type} {a b : I → Bool} (h : Flip a b) : Flip b a := by
  obtain ⟨i,ne,e⟩ := h
  exact ⟨i,ne.symm,fun j hj => (e j hj).symm⟩

theorem Change.symm (h : Change b c) : Change c b := by
  rcases h with ⟨p,q,r,s⟩|⟨p,q,r,s⟩|⟨p,q,r,s⟩|⟨p,q,r,s⟩
  · exact .inl ⟨p.symm,q.symm,r.symm,s.symm⟩
  · exact .inr (.inl ⟨p.symm,q.symm,r.symm,s.symm⟩)
  · exact .inr (.inr (.inl ⟨p.symm,q.symm,r.symm,s.symm⟩))
  · exact .inr (.inr (.inr ⟨p.symm,q.symm,r.symm,s.symm⟩))

theorem reverse {k : Nat} (p : Count (Edit t) toll b c k) : Count (Edit t) toll c b k := by
  induction p with
  | stay => exact .stay _
  | @step a d e j h _ ih =>
    have back : Edit t d a := ⟨h.2.1,h.1,h.2.2.symm⟩
    rw [Nat.add_comm,show toll a d = toll d a by simp [toll,eq_comm]]
    exact ih.trans (.single back)

private theorem one (hb : Ordinary t b) (hc : Ordinary t c) (same : b.z = c.z)
    (d : Change b c) : Same t b c := by
  have e : Edit t b c := ⟨hb,hc,d⟩
  simpa [toll,same] using Count.single (w := toll) e

def put (z : Bool) (x y : Word m) (a : A → Bool) : State m A :=
  if z then ⟨encode y,encode x,a,z⟩ else ⟨encode x,encode y,a,z⟩

def toward (z : Bool) (u v : Nat) := if z then u ≤ v else v ≤ u

theorem valid_put (h : Bounds t) (z : Bool) (x y : Word m) (a : A → Bool) :
    Ordinary t (put z x y a) ↔ toward z t.T (ell t (put z x y a)) := by
  cases z <;> simp [ordinary_iff h,Row,put,toward]

private def middleState (z : Bool) (x y : Word m) (a : A → Bool) (i : Fin m) : State m A :=
  let r := fun p : Pair m => if p.1 = i then z else encode y p
  if z then ⟨r,encode x,a,z⟩ else ⟨encode x,r,a,z⟩

private theorem valid_middle (h : Bounds t) (z : Bool) (x y : Word m) (a : A → Bool) (i : Fin m) :
    Ordinary t (middleState z x y a i) := by
  cases z <;> simp only [ordinary_iff h,Row,middleState,Bool.false_eq_true,ite_false,ite_true,intermediate,imb_encode] <;> exact .inr ⟨by first | rfl | trivial,by first | rfl | trivial⟩

private theorem swap_aux {x y : Word m} {z : Bool} {a a' : A → Bool}
    (h : Ordinary t (put z x y a)) (q : Ordinary t (put z x y a')) (e : Flip a a') :
    Same t (put z x y a) (put z x y a') := by
  cases z <;> exact one h q rfl (.inr (.inr (.inl ⟨rfl,rfl,rfl,e⟩)))

private theorem half {y : Word m} (z : Bool) (i : Fin m) :
    Flip (encode y) (fun p : Pair m => if p.1 = i then z else encode y p) := by
  refine ⟨(i, if z then !(y i) else y i),?_,?_⟩
  · cases z <;> cases e : y i <;> simp [encode,e]
  · rintro ⟨j,a⟩ ne
    by_cases eq : j = i
    · subst j
      cases z <;> cases e : y i <;> cases a <;> simp [encode,e] at ne ⊢
    · simp [eq]

private theorem rise (ok : Bounds t) {z : Bool} {x y : Word m} {a : A → Bool}
    (h : Ordinary t (put z x y a)) (i : Fin m) :
    Same t (put z x y a) (middleState z x y a i) := by
  have q := valid_middle ok z x y a i
  cases z
  · exact one h q rfl (.inr (.inl ⟨rfl,rfl,rfl,half _ _⟩))
  · exact one h q rfl (.inl ⟨rfl,rfl,rfl,half _ _⟩)

private theorem swap_pair (ok : Bounds t) {z : Bool} {x y y' : Word m} {a : A → Bool}
    (h : Ordinary t (put z x y a)) (q : Ordinary t (put z x y' a)) (e : Flip y y') :
    Same t (put z x y a) (put z x y' a) := by
  obtain ⟨i,_,rest⟩ := e
  have same : (fun p : Pair m => if p.1 = i then z else encode y p) =
      (fun p : Pair m => if p.1 = i then z else encode y' p) := by
    funext p
    by_cases d : p.1 = i
    · simp [d]
    · simp [d,encode,rest _ d]
  have k := rise ok h i
  rw [middleState,same] at k
  exact k.trans (reverse (rise ok q i))

private theorem sweep {I : Type} (xs : List I) (full : ∀ i, i ∈ xs)
    (P : (I → Bool) → State m A) (best : I → Bool)
    (allowed : ∀ u v, Ordinary t (P u) → Ordinary t (P v) → Flip u v → Same t (P u) (P v))
    (better : ∀ u v, Ordinary t (P u) → (∀ i, u i = v i ∨ v i = best i) → Ordinary t (P v))
    (x : I → Bool) (ok : Ordinary t (P x)) :
    Same t (P x) (P best) ∧ Ordinary t (P best) := by
  classical
  suffices ∀ ys : List I, ∀ y, Ordinary t (P y) → (∀ i, i ∉ ys → y i = best i) →
      Same t (P y) (P best) ∧ Ordinary t (P best) from
    this xs x ok (fun i h => (h (full i)).elim)
  intro ys
  induction ys with
  | nil =>
    intro y valid eq
    have h : y = best := funext fun i => eq i (by simp)
    subst y
    exact ⟨.stay _,valid⟩
  | cons i ys ih =>
    intro y valid eq
    by_cases e : y i = best i
    · apply ih y valid
      intro j hj
      by_cases d : j = i
      · exact d.symm ▸ e
      · exact eq j (by simp [d,hj])
    let v := fun j => if j = i then best i else y j
    have flip : Flip y v := ⟨i,by simp [v,e],fun j ne => by simp [v,ne]⟩
    have q := better y v valid (by intro j; by_cases d : j = i <;> simp [v,d])
    have pre := allowed y v valid q flip
    obtain ⟨post,bestOK⟩ := ih v q (by
      intro j hj
      by_cases d : j = i
      · simp [v,d]
      · simpa [v,d] using eq j (by simp [d,hj]))
    exact ⟨pre.trans post,bestOK⟩

private theorem better_sum {I : Type} (z : Bool) (xs : List I) (u v : I → Nat)
    (h : ∀ i, toward z (u i) (v i)) : toward z (xs.map u).sum (xs.map v).sum := by
  cases z <;> simp [toward] at h ⊢ <;> induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (h i) ih

private theorem reg_cost (w : Pair m → Nat) (x : Word m) :
    sumBits (pairs m) w (encode x) = ((List.finRange m).map fun i => w (i,x i)).sum := by
  unfold pairs sumBits
  induction List.finRange m with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    cases e : x i <;> simp [encode,e]

private def weight (t : Test m A) (z : Bool) (p : Pair m) :=
  if z then t.weight (.inl p) else t.weight (.inr (.inl p))

private def optimum (t : Test m A) (z : Bool) : Word m :=
  fun i => if z then decide (weight t z (i,false) ≤ weight t z (i,true))
                else decide (weight t z (i,true) ≤ weight t z (i,false))

private theorem toward_reg (t : Test m A) (z : Bool) (u v : Word m)
    (best : ∀ i, u i = v i ∨ v i = optimum t z i) :
    toward z (sumBits (pairs m) (weight t z) (encode u))
      (sumBits (pairs m) (weight t z) (encode v)) := by
  rw [reg_cost,reg_cost]
  apply better_sum
  intro i
  rcases best i with same|eq
  · rw [same]; simp [toward]
  · rw [eq]
    cases z
    · by_cases k : weight t false (i,true) ≤ weight t false (i,false) <;>
        cases u i <;> simp [optimum,toward,k] <;> omega
    · by_cases k : weight t true (i,false) ≤ weight t true (i,true) <;>
        cases u i <;> simp [optimum,toward,k] <;> omega

private theorem toward_aux (t : Test m A) (z : Bool) (u v : A → Bool)
    (best : ∀ i, u i = v i ∨ v i = z) :
    toward z (sumBits t.as (fun i => t.weight (.inr (.inr i))) u)
      (sumBits t.as (fun i => t.weight (.inr (.inr i))) v) := by
  apply better_sum
  intro i
  rcases best i with h|h
  · rw [h]; simp [toward]
  · rw [h]
    cases z <;> cases u i <;> simp [toward]

private theorem hub (h : Bounds t) (z : Bool) (x y : Word m) (a : A → Bool)
    (ok : Ordinary t (put z x y a)) :
    Same t (put z x y a) (put z x (optimum t z) (fun _ => z)) := by
  have reg (u v : Word m) (p : Ordinary t (put z x u a))
      (best : ∀ i, u i = v i ∨ v i = optimum t z i) : Ordinary t (put z x v a) := by
    rw [valid_put h] at p ⊢
    have q := toward_reg t z u v best
    cases z
    · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) q) (Nat.le_refl _)) p
    · exact Nat.le_trans p (Nat.add_le_add (Nat.add_le_add q (Nat.le_refl _)) (Nat.le_refl _))
  obtain ⟨pre,next⟩ := sweep (List.finRange m) List.mem_finRange
    (fun w => put z x w a) (optimum t z) (fun _ _ => swap_pair h) reg y ok
  let y' := optimum t z
  have aux (u v : A → Bool) (p : Ordinary t (put z x y' u))
      (best : ∀ i, u i = v i ∨ v i = z) : Ordinary t (put z x y' v) := by
    rw [valid_put h] at p ⊢
    have q := toward_aux t z u v best
    cases z <;> simp [put,toward,ell] at p q ⊢ <;> omega
  obtain ⟨post,_⟩ := sweep t.as t.allAux (fun w => put z x y' w)
    (fun _ => z) (fun _ _ => swap_aux) aux a next
  exact pre.trans post

theorem within_mode (h : Bounds t) {z : Bool} {x y y' : Word m} {a a' : A → Bool}
    (p : Ordinary t (put z x y a)) (q : Ordinary t (put z x y' a')) :
    Same t (put z x y a) (put z x y' a') :=
  (hub h z x y a p).trans (reverse (hub h z x y' a' q))

end Bloom.Logic

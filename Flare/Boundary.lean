import Flare.Pattern
import Flare.Resilience

namespace Flare.Stack

open Sections Relation

variable {n : ℕ}

private def SeedStep (f : Facet n) (x y : Vertex n) :=
  Inc f x ∧ Inc f y ∧ ∃ i, neighbor x i = y

private theorem back {f : Facet n} {x y : Vertex n} (h : ReflTransGen (SeedStep f) x y) :
    ReflTransGen (SeedStep f) y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.head ⟨e.2.1,e.1,neighbor_rev e.2.2⟩

private theorem common {f g : Facet n} {x y : Vertex n} (ne : f ≠ g)
    (fx : Inc f x) (fy : Inc f y) (gx : Inc g x) (gy : Inc g y) :
    ReflTransGen (SeedStep f) x y := by
  obtain ⟨i,rfl⟩ := (inc_iff f x).mp fx
  obtain ⟨j,rfl⟩ := (inc_iff g x).mp gx
  have ij : i ≠ j := fun e => ne (congrArg (facet x) e)
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ l, l ≠ k → l = i ∨ l = j := by decide
  obtain ⟨k,hk⟩ := third i j ij
  have edge := edge_unique (v := x) (w := y) (i := k) (by
    intro l hl
    rcases hk l hl with rfl | rfl <;> assumption)
  rcases edge with rfl | e
  · exact .refl
  · exact .single ⟨fx,fy,k,e.symm⟩

private theorem next_level (j : Level n) :
    ∃ k : Level n, near j k ∧ j.val % 2 ≠ k.val % 2 := by
  by_cases h : j.val = 0
  · exact ⟨⟨1,by omega⟩,by unfold near; simp only; omega, by simp [h]⟩
  · exact ⟨⟨j.val-1,by omega⟩,by unfold near; simp only; omega, by simp only; omega⟩

private theorem cap_path (s : Bool) (x y : Vertex n) (hx : Inc (.inl s) x)
    (hy : Inc (.inl s) y) : ReflTransGen (SeedStep (.inl s)) x y := by
  obtain ⟨j,a,b⟩ := x
  obtain ⟨k,u,v⟩ := y
  have eq : j = k := by
    change j.val = _ at hx
    change k.val = _ at hy
    exact Fin.ext (hx.trans hy.symm)
  subst k
  have matchParity (r : ℕ) (hr : r < 2) : ∃ l, near l j ∧ l.val % 2 = r := by
    obtain ⟨l,hl,ne⟩ := next_level j
    by_cases hj : j.val % 2 = r
    · exact ⟨j,by unfold near; omega,hj⟩
    · exact ⟨l,⟨hl.2,hl.1⟩,by omega⟩
  obtain ⟨i,hi,even⟩ := matchParity 0 (by decide)
  obtain ⟨l,hl,odd⟩ := matchParity 1 (by decide)
  have mid : Inc (.inl s) (j,a,v) := hx
  exact (common (g := .inr (i,a)) (by simp) hx mid
    ⟨hi,by simp [signAt,even]⟩ ⟨hi,by simp [signAt,even]⟩).trans
    (common (g := .inr (l,v)) (by simp) mid hy
      ⟨hl,by simp [signAt,odd]⟩ ⟨hl,by simp [signAt,odd]⟩)

private theorem to_middle {j k : Level n} {s : Bool} {a : Bool × Bool}
    (h : Inc (.inr (j,s)) (k,a)) :
    ReflTransGen (SeedStep (.inr (j,s))) (k,a) (j,a) := by
  by_cases e : j = k
  · subst k
    exact .refl
  have near' : near j k := h.1
  exact common (g := .inr (k,signAt k (k,a))) (by simp [e]) h
    ⟨by unfold near; simp, h.2⟩ ⟨by unfold near; simp,rfl⟩ ⟨⟨near'.2,near'.1⟩,rfl⟩

private theorem side_path (j : Level n) (s : Bool) (x y : Vertex n)
    (hx : Inc (.inr (j,s)) x) (hy : Inc (.inr (j,s)) y) :
    ReflTransGen (SeedStep (.inr (j,s))) x y := by
  obtain ⟨u,a,b⟩ := x
  obtain ⟨v,c,d⟩ := y
  obtain ⟨k,hk,opposite⟩ := next_level j
  have left : Inc (.inr (j,s)) (k,a,b) := ⟨hk,hx.2⟩
  have right : Inc (.inr (j,s)) (k,c,d) := ⟨hk,hy.2⟩
  have mid : ReflTransGen (SeedStep (.inr (j,s))) (k,a,b) (k,c,d) := by
    by_cases eq : (a,b) = (c,d)
    · rw [eq]
    refine .single ⟨left,right,1,?_⟩
    change (if k.val % 2 = 0 then (k,!a,b) else (k,a,!b)) = (k,c,d)
    have same : signAt j (k,a,b) = signAt j (k,c,d) := left.2.symm.trans right.2
    unfold signAt at same
    have flip : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
    by_cases he : k.val % 2 = 0
    · have ho : j.val % 2 ≠ 0 := by omega
      simp [ho] at same
      subst d
      rw [ite_eq_left he, flip a c (fun e => eq (by rw [e]))]
    · have ho : j.val % 2 = 0 := by omega
      simp [ho] at same
      subst c
      rw [ite_eq_right he, flip b d (fun e => eq (by rw [e]))]
  exact (to_middle hx).trans ((back (to_middle left)).trans
    (mid.trans ((to_middle right).trans (back (to_middle hy)))))

private theorem seed_path (f : Facet n) (v w : Vertex n) (hv : Inc f v) (hw : Inc f w) :
    ReflTransGen (SeedStep f) v w := by
  rcases f with s | ⟨j,s⟩
  · exact cap_path s _ _ hv hw
  · exact side_path j s _ _ hv hw

variable (o : Order n)

private abbrev Walk (f : Sheet n) :=
  ReflTransGen (fun x y => Adjoins o x y ∧ Uses o f x ∧ Uses o f y)

private theorem rim_segment (f : Facet n) (v : Vertex n) (a b : Corner)
    (ha : holds o f v a) (hb : holds o f v b) : Walk o (.inl f) (v,a) (v,b) := by
  have complete : ∀ i j, rim i → rim j → i = j ∨ darts i j ∨ darts j i := by decide
  rcases complete a b ha.1 hb.1 with rfl | e
  · exact .refl
  · exact .single ⟨Or.inl ⟨rfl,e⟩,ha,hb⟩

private theorem join_rims (x y : Vertex n) (h : ∃ i, neighbor x i = y) :
    ∃ a, rim a ∧ neighbor x (o x (index a)) = y := by
  obtain ⟨i,hi⟩ := h
  exact ⟨tip ((o x).symm i), rim_tip _, by simpa using hi⟩

private theorem core_walk (f : Facet n) (v w : Vertex n) (p q : Corner)
    (hp : holds o f v p) (hq : holds o f w q) : Walk o (.inl f) (v,p) (w,q) := by
  have path := seed_path f v w hp.2.1 hq.2.1
  induction path generalizing q with
  | refl => exact rim_segment o f v p q hp hq
  | @tail x y _ step ih =>
    obtain ⟨hx,hy,edge⟩ := step
    obtain ⟨a,ra,ea⟩ := join_rims o x y edge
    obtain ⟨b,rb,eb⟩ := join_rims o y x (neighbor_rev edge)
    have ha : holds o f x a := ⟨ra,hx,ea.symm ▸ hy⟩
    have hb : holds o f y b := ⟨rb,hy,eb.symm ▸ hx⟩
    have adj : Adjoins o (x,a) (y,b) := Or.inr ⟨ra,rb,ea,eb⟩
    exact ((ih a ha).tail ⟨adj,ha,hb⟩).trans (rim_segment o f y b q hb hq)

private theorem panel_two : ∀ s, ∀ a ∈ vertices s, ∀ b ∈ vertices s,
    a = b ∨ (darts a b ∨ darts b a) ∨
      ∃ c ∈ vertices s, (darts a c ∨ darts c a) ∧ (darts c b ∨ darts b c) := by decide

private theorem panel_walk (v : Vertex n) (s : Panel) (a b : Corner)
    (ha : a ∈ vertices s) (hb : b ∈ vertices s) :
    Walk o (.inr (v,s)) (v,a) (v,b) := by
  have step (i j : Corner) (hi : i ∈ vertices s) (hj : j ∈ vertices s)
      (h : darts i j ∨ darts j i) : Walk o (.inr (v,s)) (v,i) (v,j) :=
    .single ⟨Or.inl ⟨rfl,h⟩,⟨rfl,hi⟩,⟨rfl,hj⟩⟩
  rcases panel_two s a ha b hb with rfl | e | ⟨c,hc,f,g⟩
  · exact .refl
  · exact step a b ha hb e
  · exact (step a c ha hc f).trans (step c b hc hb g)

theorem face_nonempty (f : Sheet n) : ∃ x, Uses o f x := by
  rcases f with g | ⟨v,s⟩
  · obtain ⟨v,hv⟩ := facet_nonempty g
    obtain ⟨i,rfl⟩ := (inc_iff _ _).mp hv
    have spare : ∀ i : Fin 3, ∃ j, i ≠ j := by decide
    obtain ⟨j,hj⟩ := spare i
    obtain ⟨a,ra,ea⟩ := join_rims o v (neighbor v j) ⟨j,rfl⟩
    exact ⟨(v,a),ra,hv, ea.symm ▸ (inc_neighbor _ _ _).mpr hj⟩
  · exact ⟨(v,(pair s).1),rfl,(pair_spec s).1⟩

theorem face_connected (f : Sheet n) (a b : Slot n) (ha : Uses o f a) (hb : Uses o f b) :
    ReflTransGen (fun x y => Adjoins o x y ∧ Uses o f x ∧ Uses o f y) a b := by
  obtain ⟨x,p⟩ := a
  obtain ⟨y,q⟩ := b
  rcases f with g | ⟨v,s⟩
  · exact core_walk o g x y p q ha hb
  · obtain ⟨hx,hp⟩ := ha
    obtain ⟨hy,hq⟩ := hb
    subst x
    subst y
    exact panel_walk o v s p q hp hq

end Flare.Stack

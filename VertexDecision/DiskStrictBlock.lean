import VertexDecision.DiskStrictPanel

noncomputable section
namespace VertexDecision.DiskStrict
open Flare Branches

def west (p x : V2) := x.1 ≤ p.1 ∧ (x.1 = p.1 → x = p)
def east (p x : V2) := p.1 ≤ x.1 ∧ (x.1 = p.1 → x = p)

structure Span (a b : V2) (S : Set V2) : Prop where
  first : a ∈ S
  last : b ∈ S
  width : a.1 < b.1
  left : ∀ x ∈ S, east a x
  right : ∀ x ∈ S, west b x

variable {a b c w p q u v : V2} {S T : Set V2}

theorem Span.meets (s : Span a b S) (t : Span b c T) : S ∩ T = {b} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨s.last,t.first⟩)
  rintro x ⟨l,r⟩
  exact (s.right x l).2 ((s.right x l).1.antisymm (t.left x r).1)

theorem Span.follow (s : Span a b S) (t : Span b c T) : Span a c (S ∪ T) := by
  refine ⟨.inl s.first,.inr t.last,s.width.trans t.width,?_,?_⟩
  · rintro x (l|r)
    · exact s.left x l
    have lt := s.width.trans_le (t.left x r).1
    exact ⟨lt.le,fun e => (lt.ne' e).elim⟩
  rintro x (l|r)
  · have lt := (s.right x l).1.trans_lt t.width
    exact ⟨lt.le,fun e => (lt.ne e).elim⟩
  exact t.right x r

theorem Span.apart {d : V2} (s : Span a b S) (t : Span c d T) (gap : b.1 < c.1) :
    Disjoint S T :=
  Set.disjoint_left.mpr fun x l r => gap.not_ge ((t.left x r).1.trans (s.right x l).1)

theorem east_hull (e : ∀ x ∈ S, east a x) : ∀ x ∈ convexHull ℝ S, east a x := by
  have k : ∀ x ∈ S, Exposed (-1,0) a x := by simpa [Exposed,dot2,east] using e
  simpa [Exposed,dot2,east] using exposed_hull k

theorem west_hull (e : ∀ x ∈ S, west a x) : ∀ x ∈ convexHull ℝ S, west a x := by
  have k : ∀ x ∈ S, Exposed (1,0) a x := by simpa [Exposed,dot2,west] using e
  simpa [Exposed,dot2,west] using exposed_hull k

variable {P Q A B C W : V3} {t : ℝ} {g : V3 → V2}

def sheet (P Q A B : V3) (g : V3 → V2) :=
  convexHull ℝ (g '' {x | lateralPanel P Q A B x})

theorem Panel.span (panel : Panel P Q A B t g) : Span (g A) (g B) (sheet P Q A B g) := by
  refine ⟨subset_convexHull ℝ _ ⟨A,.inr (.inr (.inl rfl)),rfl⟩,
    subset_convexHull ℝ _ ⟨B,.inr (.inr (.inr rfl)),rfl⟩,panel.forward,east_hull ?_,west_hull ?_⟩
  · rintro _ ⟨x,e,rfl⟩
    by_cases isA : x = A
    · subst x
      exact ⟨le_rfl,fun _ => rfl⟩
    have l : (g A).1 < (g x).1 := by
      rcases e with h|h|h|h
      · exact (panel.inside x (.inl h)).1
      · exact (panel.inside x (.inr h)).1
      · exact (isA h).elim
      · exact h.symm ▸ panel.forward
    exact ⟨l.le,fun eq => (l.ne' eq).elim⟩
  rintro _ ⟨x,e,rfl⟩
  by_cases isB : x = B
  · subst x
    exact ⟨le_rfl,fun _ => rfl⟩
  have l : (g x).1 < (g B).1 := by
    rcases e with h|h|h|h
    · exact (panel.inside x (.inl h)).2.1
    · exact (panel.inside x (.inr h)).2.1
    · exact h.symm ▸ panel.forward
    · exact (isB h).elim
  exact ⟨l.le,fun eq => (l.ne eq).elim⟩

theorem Panel.above (panel : Panel P Q A B t g) (tp : 0 < t) :
    ∀ x ∈ sheet P Q A B g, (g B).2 ≤ x.2 := by
  have cv : Convex ℝ {x : V2 | (g B).2 ≤ x.2} := by
    rintro x (hx : (g B).2 ≤ x.2) y (hy : (g B).2 ≤ y.2) u v hu hv e
    change (g B).2 ≤ (u • x + v • y).2
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    exact (show (g B).2 = u*(g B).2+v*(g B).2 by rw [← add_mul,e,one_mul]).le.trans
      (add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv))
  refine fun _ h => convexHull_min ?_ cv h
  rintro _ ⟨x,e,rfl⟩
  change (g B).2 ≤ (g x).2
  rcases e with h|h|h|h
  · linarith only [panel.horizontal,tp,(panel.inside x (.inl h)).2.2]
  · linarith only [panel.horizontal,tp,(panel.inside x (.inr h)).2.2]
  · exact h.symm ▸ panel.horizontal.ge
  · exact h.symm ▸ le_rfl

theorem Join.overhang (edge : Join A B C W p w q u v) (s : Span a p S)
    (len : sq2 (p-a) = sq3 (B-A)) (level : a.2 = p.2) : a.1 < u.1 := by
  have f := edge.first
  have swap : sq3 (A-B) = sq3 (B-A) := by
    simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [swap,← len] at f
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub,level] at f
  have lt : (u.1-p.1)^2 < (p.1-a.1)^2 := by
    linarith only [f,sq_pos_of_ne_zero (sub_ne_zero.mpr edge.uBelow.ne)]
  have g := (abs_lt.mp (abs_lt_of_sq_lt_sq lt (sub_nonneg.mpr s.width.le))).1
  linarith only [g]

structure Block (a p w q c u v : V2) (S T : Set V2) : Prop where
  left : S ∩ Tri w p u = {p}
  tip : Tri w p u ∩ Tri w q v = {w}
  right : Tri w q v ∩ T = {q}
  outer : Disjoint S T
  early : Disjoint S (Tri w q v)
  late : Disjoint (Tri w p u) T
  inside : Span a c ((S ∪ Tri w p u) ∪ (Tri w q v ∪ T))
  first : ∀ x ∈ Tri w p u ∪ Tri w q v ∪ T, a.1 < x.1
  last : ∀ x ∈ S ∪ Tri w p u ∪ Tri w q v, x.1 < c.1

theorem Join.block (edge : Join A B C W p w q u v) (s : Span a p S) (t : Span q c T)
    (rise : ∀ x ∈ S, p.2 ≤ x.2) (low : w.2 < p.2)
    (len : sq2 (p-a) = sq3 (B-A)) (level : a.2 = p.2) :
    Block a p w q c u v S T := by
  have aU := edge.overhang s len level
  have pw := edge.start
  have wq := edge.finish.trans edge.vWest
  have leftX : ∀ x ∈ Tri w p u, a.1 < x.1 := by
    have cv : Convex ℝ {x : V2 | a.1 < x.1} := by
      have lin : IsLinearMap ℝ (fun x : V2 => x.1) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
      exact convex_halfSpace_gt lin _
    refine fun _ h => convexHull_min ?_ cv h
    simp only [Set.subset_def,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_ofPred_eq]
    rintro x (rfl|rfl|rfl)
    · exact s.width.trans pw
    · exact s.width
    · exact aU
  have tipL : ∀ x ∈ Tri w p u, west w x := by
    simpa [west,Exposed,dot2] using extreme (n:=(1,0)) (p:=w) (x:=p) (y:=u)
      (by simpa [dot2] using pw) (by simpa [dot2] using edge.uWest.trans pw)
  have middle : Span w q (Tri w q v) := by
    refine ⟨subset_convexHull ℝ _ (by simp),subset_convexHull ℝ _ (by simp),wq,?_,west_hull ?_⟩
    · simpa [east,Exposed,dot2] using extreme (n:=(-1,0)) (p:=w) (x:=q) (y:=v)
        (by simpa [dot2] using wq) (by simpa [dot2] using edge.finish)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro x (rfl|rfl|rfl)
    · exact ⟨wq.le,fun e => (wq.ne e).elim⟩
    · exact ⟨le_rfl,fun _ => rfl⟩
    · exact ⟨edge.vWest.le,fun e => (edge.vWest.ne e).elim⟩
  have start : Span a w (S ∪ Tri w p u) := by
    refine ⟨.inl s.first,.inr (subset_convexHull ℝ _ (by simp)),s.width.trans pw,?_,?_⟩
    · rintro x (e|e)
      · exact s.left x e
      exact ⟨(leftX x e).le,fun g => ((leftX x e).ne' g).elim⟩
    rintro x (e|e)
    · have l := (s.right x e).1.trans_lt pw
      exact ⟨l.le,fun g => (l.ne g).elim⟩
    exact tipL x e
  refine ⟨?_,edge.contact,middle.meets t,s.apart t (pw.trans wq),s.apart middle pw,
    (start.apart t wq).mono_left Set.subset_union_right,start.follow (middle.follow t),?_,?_⟩
  · refine Set.Subset.antisymm ?_
      (Set.singleton_subset_iff.mpr ⟨s.last,subset_convexHull ℝ _ (by simp)⟩)
    rintro x ⟨l,r⟩
    have below : ∀ x ∈ Tri w p u, Exposed (0,1) p x := by
      apply exposed_hull
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Exposed,dot2,zero_mul,one_mul,zero_add]
      rintro x (rfl|rfl|rfl)
      · exact ⟨low.le,fun e => (low.ne e).elim⟩
      · exact ⟨le_rfl,fun _ => rfl⟩
      · exact ⟨edge.uBelow.le,fun e => (edge.uBelow.ne e).elim⟩
    have m := below x r
    simp only [Exposed,dot2,zero_mul,one_mul,zero_add] at m
    exact m.2 (m.1.antisymm (rise x l))
  · rintro x ((e|e)|e)
    · exact leftX x e
    · exact start.width.trans_le (middle.left x e).1
    exact (start.width.trans wq).trans_le (t.left x e).1
  rintro x (e|e)
  · exact (start.right x e).1.trans_lt (wq.trans t.width)
  exact (middle.right x e).1.trans_lt t.width

end VertexDecision.DiskStrict

import VertexDecision.DiskShortMetricPath
import VertexDecision.DiskStrictClearBlock

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare DiskStrict Branches DiskArms

variable {d : Profile} {t q : ℝ} {W : V3} {i : Index} {s : Piece} {r : Bool} {x y : V2}

def MarginAt (d : Profile) (t : ℝ) := ∀ i (g : V3 → V2),
  Panel (d.foot i) (d.foot (next i)) (d.point t i) (d.point t (next i)) t g →
  Margin d.C.M t (g (d.point t i)) (g (d.point t (next i))) (g (d.foot i))

theorem Close.margins (h : d.Close t) (ok : d.C.Valid q) (tp : 0 < t) : d.MarginAt t := by
  intro i g f
  rcases d.near ok i (d.foot i) (h.nearby i i) (h.nearby (next i) i) with ⟨l,r⟩|⟨l,r⟩
  · exact f.margin d.C.big tp l.ray r.ray (strong_angle (arms l r d.C.big tp) d.C.big tp)
  refine f.margin d.C.big tp r.ray l.ray ?_
  rw [show ∀ a b, dot3 a b = dot3 b a from fun a b => by simp [dot3,mul_comm]]
  exact strong_angle (arms l r d.C.big tp) d.C.big tp

def Corner (s : Piece) (d : Profile) (t : ℝ) (k : Index) (r : Bool) (x : V2) :=
  ∃ g : V3 → V2,
    Panel (d.foot k) (d.foot (next k)) (d.point t k) (d.point t (next k)) t g ∧
    g (d.point t k) = s.base r ∧ g (d.point t (next k)) = s.last r ∧
    sheet (d.foot k) (d.foot (next k)) (d.point t k) (d.point t (next k)) g = s.face r ∧
    g (d.foot k) = x

theorem Realizes.corner (h : Realizes d t W i s) (r : Bool) :
    ∃ x, Corner s d t (if r then next i else i) r x := by
  cases r
  · obtain ⟨g,t,e,f,u⟩ := h.1
    exact ⟨_,g,t,e,f,u,rfl⟩
  obtain ⟨g,t,e,f,u⟩ := h.2.1
  exact ⟨_,g,t,e,f,u,rfl⟩

theorem Corner.margin (h : Corner s d t i r x) (m : d.MarginAt t) :
    Margin d.C.M t (s.base r) (s.last r) x := by
  obtain ⟨g,f,a,c,_,rfl⟩ := h
  rw [← a,← c]
  exact m i g f

theorem Corner.on_sheet (h : Corner s d t i r x) : x ∈ s.face r := by
  obtain ⟨g,f,a,c,u,rfl⟩ := h
  rw [← u]
  exact subset_convexHull ℝ _ ⟨_,.inl rfl,rfl⟩

theorem Realizes.spans (h : Realizes d t W i s) :
    Span s.a s.p s.S ∧ Span s.q s.c s.T ∧ s.a.2 = s.p.2 ∧ s.q.2 = s.c.2 := by
  obtain ⟨⟨g,f,a,p,u⟩,⟨v,k,q,c,w⟩,_⟩ := h
  rw [← a,← p,← u,← q,← c,← w]
  exact ⟨f.span,k.span,f.horizontal,k.horizontal⟩

theorem Realizes.drops (h : Realizes d t W i s) (mp : 0 < d.C.M) (tp : 0 < t) :
    s.w.2 < s.p.2 ∧ s.q.2+1000*d.C.M*t < s.a.2 := by
  obtain ⟨m,lo,u,v⟩ := h.2.2.1
  have pos := mul_pos (mul_pos (show (0:ℝ) < 500 by norm_num) mp) tp
  rw [← u,← v]
  simp only [diagonal]
  exact ⟨by linarith only [pos,lo],by linarith only [h.spans.2.2.1,lo]⟩

theorem Realizes.caps (h : Realizes d t W i s) (mp : 0 < d.C.M) (tp : 0 < t) :
    (∀ y ∈ s.firstCap, y.1 ≤ s.w.1 ∧ y.2 ≤ s.p.2) ∧
    (∀ y ∈ s.lastCap, s.w.1 ≤ y.1 ∧ y.1 ≤ s.q.1) := by
  have e := h.2.2.2
  have wq := e.finish.trans e.vWest
  constructor
  · intro y hit
    have right := extreme (n:=(1,0)) (p:=s.w) (x:=s.p) (y:=s.u)
      (by simpa [dot2] using e.start) (by simpa [dot2] using e.uWest.trans e.start) y hit
    have upper : ∀ z ∈ s.firstCap, Exposed (0,1) s.p z := by
      apply exposed_hull
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Exposed,dot2,zero_mul,one_mul,zero_add]
      rintro _ (rfl|rfl|rfl)
      · exact ⟨(h.drops mp tp).1.le,fun a => ((h.drops mp tp).1.ne a).elim⟩
      · exact ⟨le_rfl,fun _ => rfl⟩
      · exact ⟨e.uBelow.le,fun a => (e.uBelow.ne a).elim⟩
    exact ⟨by simpa [dot2] using right.1,by simpa [dot2] using (upper y hit).1⟩
  intro y hit
  have left := extreme (n:=(-1,0)) (p:=s.w) (x:=s.q) (y:=s.v)
    (by simpa [dot2] using wq) (by simpa [dot2] using e.finish) y hit
  have right : ∀ z ∈ s.lastCap, west s.q z := by
    apply west_hull
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro _ (rfl|rfl|rfl)
    · exact ⟨wq.le,fun a => (wq.ne a).elim⟩
    · exact ⟨le_rfl,fun _ => rfl⟩
    · exact ⟨e.vWest.le,fun a => (e.vWest.ne a).elim⟩
  exact ⟨by simpa [dot2] using left.1,(right y hit).1⟩

theorem Realizes.window (h : Realizes d t W i s) (mp : 0 < d.C.M) (tp : 0 < t)
    (m : Margin d.C.M t (s.base r) (s.last r) x) (hit : y ∈ square t x) :
    s.a.1 < y.1 ∧ y.1 < s.c.1 ∧ y ∉ s.rest r := by
  have e := h.2.2.2
  have wq := e.finish.trans e.vWest
  have pw := e.start
  obtain ⟨l,u,f,_⟩ := m.around tp hit
  obtain ⟨L,R,g,_⟩ := h.spans
  obtain ⟨left,right⟩ := h.caps mp tp
  cases r
  · change s.a.1 < y.1 at l
    change y.1 < s.p.1 at u
    change s.a.2 < y.2 at f
    refine ⟨l,u.trans (pw.trans (wq.trans R.width)),?_⟩
    rintro ((z|z)|z)
    · exact f.not_ge ((left y z).2.trans_eq g.symm)
    · exact (u.trans pw).not_ge (right y z).1
    · exact (u.trans (pw.trans wq)).not_ge (R.left _ z).1
  change s.q.1 < y.1 at l
  change y.1 < s.c.1 at u
  refine ⟨L.width.trans (pw.trans (wq.trans l)),u,?_⟩
  rintro ((z|z)|z)
  · exact (pw.trans (wq.trans l)).not_ge (L.right _ z).1
  · exact (wq.trans l).not_ge (left y z).1
  · exact l.not_ge (right y z).2

namespace Path

variable {o : Index} {z : V2} (s : Path d t W o z)

def other (i : Fin 11 × Bool) :=
  (s.part i.1).rest i.2 ∪ {y | ∃ j, j ≠ i.1 ∧ y ∈ (s.part j).full}

def joint (i : Fin 11 × Bool) (x : V2) :=
  Corner (s.part i.1) d t (label o i) i.2 x

theorem has_joint (i : Fin 11 × Bool) : ∃ x, s.joint i x := (s.fits i.1).corner i.2

theorem columns : StrictMono (fun i => (s.part i).a.1) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have h := (s.part i.castSucc).bounds.width
  rw [s.link i.castSucc i.succ rfl] at h
  exact h

theorem to_right {i j : Fin 11} (h : i < j) :
    (s.part i).c.1 ≤ (s.part j).a.1 := by
  let k : Fin 11 := ⟨i.val+1,by omega⟩
  have le : k ≤ j := h
  rw [s.link i k rfl]
  exact s.columns.monotone le

theorem descending (mp : 0 < d.C.M) (tp : 0 < t) :
    StrictMono (fun i => -(s.part i).a.2) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have step := s.fits i.castSucc
  have drop := (step.drops mp tp).2
  rw [step.spans.2.2.2,s.link i.castSucc i.succ rfl] at drop
  exact neg_lt_neg (lt_trans (lt_add_of_pos_right _ (by positivity)) drop)

theorem initial_height (mp : 0 < d.C.M) (tp : 0 < t)
    {i : Fin 11 × Bool} (e : i ≠ (0,false)) :
    ((s.part i.1).base i.2).2+1000*d.C.M*t < z.2 := by
  rcases i with ⟨i,_|_⟩
  · have hi : (1 : Fin 11) ≤ i := by
      have ne : i ≠ 0 := fun g => e (Prod.ext g rfl)
      omega
    have le := neg_le_neg_iff.mp ((s.descending mp tp).monotone hi)
    have drop := ((s.fits 0).drops mp tp).2
    rw [(s.fits 0).spans.2.2.2,s.link 0 1 rfl,s.first] at drop
    exact (add_le_add_left le _).trans_lt drop
  have bound := neg_le_neg_iff.mp ((s.descending mp tp).monotone (Fin.zero_le i))
  rw [s.first] at bound
  exact ((s.fits i).drops mp tp).2.trans_le bound

structure Safe (s : Path d t W o z) (i : Fin 11 × Bool) (x : V2) : Prop where
  assigned : s.joint i x
  whole : ∀ y ∈ square t x, (s.part i.1).a.1 < y.1 ∧ y.1 < (s.part i.1).c.1
  window : ∀ y ∈ square t x,
    ((s.part i.1).base i.2).1 < y.1 ∧ y.1 < ((s.part i.1).last i.2).1
  misses : Disjoint (square t x) (s.other i)
  lower : i ≠ (0,false) → ∀ y ∈ square t x, y.2 < z.2

theorem safe (big : 10000 ≤ d.C.M) (tp : 0 < t) (m : d.MarginAt t)
    {i : Fin 11 × Bool} (hit : s.joint i x) : s.Safe i x := by
  have mp : 0 < d.C.M := by linarith only [big]
  have edge := Corner.margin hit m
  have l {y : V2} := (s.fits i.1).window (y:=y) mp tp edge
  refine ⟨hit,fun y h => ⟨(l h).1,(l h).2.1⟩,
    fun y h => ⟨(edge.around tp h).1,(edge.around tp h).2.1⟩,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro y a (r|⟨j,ne,h⟩)
    · exact (l a).2.2 r
    rcases ne.lt_or_gt with e|e
    · exact (l a).1.not_ge (((s.part j).bounds.right y h).1.trans (s.to_right e))
    exact (l a).2.1.not_ge ((s.to_right e).trans ((s.part j).bounds.left y h).1)
  intro ne y h
  linarith only [s.initial_height mp tp ne,(edge.around tp h).2.2.2,
    mul_le_mul_of_nonneg_right big tp.le,tp]

variable {s}

theorem Safe.separate {i j : Fin 11 × Bool} (a : s.Safe i x) (c : s.Safe j y) (e : i ≠ j) :
    Disjoint (square t x) (square t y) := by
  apply Set.disjoint_left.mpr
  intro p h k
  rcases lt_trichotomy i.1 j.1 with l|l|l
  · exact (a.whole p h).2.not_ge ((s.to_right l).trans (c.whole p k).1.le)
  · obtain ⟨i,u⟩ := i
    obtain ⟨j,v⟩ := j
    change i = j at l
    subst j
    have gap := (s.fits i).2.2.2
    have g := gap.start.trans (gap.finish.trans gap.vWest)
    cases u <;> cases v
    · exact e rfl
    · exact (g.trans (c.window p k).1).not_ge (a.window p h).2.le
    · exact (g.trans (a.window p h).1).not_ge (c.window p k).2.le
    · exact e rfl
  exact (c.whole p k).2.not_ge ((s.to_right l).trans (a.whole p h).1.le)

theorem clearance (h : d.Close t) (ok : d.C.Valid q) (tp : 0 < t) (s : Path d t W o z) :
    ∃ f : Fin 11 × Bool → V2, (∀ i, s.Safe i (f i)) ∧
      ∀ i j, i ≠ j → Disjoint (square t (f i)) (square t (f j)) := by
  choose f hit using s.has_joint
  have m := h.margins ok tp
  have safe' (i) := s.safe d.C.big tp m (hit i)
  exact ⟨f,safe',fun i j => (safe' i).separate (safe' j)⟩

end Path
end VertexDecision.DiskSection.ShortBand.Profile

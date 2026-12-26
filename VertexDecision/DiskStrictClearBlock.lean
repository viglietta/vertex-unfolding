import VertexDecision.DiskStrictClearMetric

noncomputable section
namespace VertexDecision.DiskStrict
open Flare DiskSection Branches

def square (t : ℝ) (x : V2) : Set V2 :=
  {y | |y.1-x.1| ≤ t/8 ∧ |y.2-x.2| ≤ t/8}

variable {M t : ℝ} {x y a b : V2}

theorem Margin.around (m : Margin M t a b x) (tp : 0 < t) (h : y ∈ square t x) :
    a.1 < y.1 ∧ y.1 < b.1 ∧ a.2 < y.2 ∧ y.2 < a.2+7*M*t+t/8 := by
  have l := abs_le.mp h.1
  have r := abs_le.mp h.2
  exact ⟨by linarith only [l.1,tp,m.left],by linarith only [l.2,tp,m.right],
    by linarith only [r.1,tp,m.rise],by linarith only [r.2,m.high]⟩

theorem disk_subset (tp : 0 < t) (x : V2) :
    {y | sq2 (y-x) ≤ (t/8)^2} ⊆ square t x := by
  intro y h
  change sq2 (y-x) ≤ (t/8)^2 at h
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at h
  exact ⟨abs_le_of_sq_le_sq (by linarith only [h,sq_nonneg (y.2-x.2)]) (by positivity),
    abs_le_of_sq_le_sq (by linarith only [h,sq_nonneg (y.1-x.1)]) (by positivity)⟩

namespace Piece

def base (s : Piece) (r : Bool) := if r then s.q else s.a
def last (s : Piece) (r : Bool) := if r then s.c else s.p
def face (s : Piece) (r : Bool) := if r then s.T else s.S
def rest (s : Piece) (r : Bool) := if r then s.before else s.after

variable {D : Type} {b : Batch D} {d : D} {i : Index} {s : Piece} {r : Bool}

def Corner (s : Piece) (b : Batch D) (d : D) (k : Index) (r : Bool) (x : V2) :=
  ∃ g : V3 → V2,
    Panel ((b.chart d).foot k) ((b.chart d).foot (next k)) (b.low d k) (b.high d k) (b.t d) g ∧
    g (b.low d k) = s.base r ∧ g (b.high d k) = s.last r ∧
    sheet ((b.chart d).foot k) ((b.chart d).foot (next k)) (b.low d k) (b.high d k) g = s.face r ∧
    g ((b.chart d).foot k) = x

theorem Realizes.corner (h : s.Realizes b M d i) (r : Bool) :
    ∃ x, s.Corner b d (if r then next i else i) r x := by
  cases r
  · obtain ⟨g,t,e,f,u⟩ := h.1
    exact ⟨_,g,t,e,f,u,rfl⟩
  obtain ⟨g,t,e,f,u⟩ := h.2.1
  exact ⟨_,g,t,e,f,u,rfl⟩

theorem Corner.margin (h : s.Corner b d i r x) (m : b.MarginAt M d) :
    Margin M (b.t d) (s.base r) (s.last r) x := by
  obtain ⟨g,f,a,c,_,rfl⟩ := h
  rw [← a,← c]
  exact m i g f

theorem Corner.on_sheet (h : s.Corner b d i r x) : x ∈ s.face r := by
  obtain ⟨g,f,a,c,u,rfl⟩ := h
  rw [← u]
  exact subset_convexHull ℝ _ ⟨_,.inl rfl,rfl⟩

theorem Realizes.spans (h : s.Realizes b M d i) :
    Span s.a s.p s.S ∧ Span s.q s.c s.T ∧ s.a.2 = s.p.2 ∧ s.q.2 = s.c.2 := by
  obtain ⟨⟨g,f,a,p,u⟩,⟨v,k,q,c,w⟩,_⟩ := h
  rw [← a,← p,← u,← q,← c,← w]
  exact ⟨f.span,k.span,f.horizontal,k.horizontal⟩

theorem Realizes.drops (h : s.Realizes b M d i) (mp : 0 < M) (tp : 0 < b.t d) :
    s.w.2 < s.p.2 ∧ s.q.2+1000*M*b.t d < s.a.2 := by
  obtain ⟨m,lo,u,v⟩ := h.2.2.1
  have pos := mul_pos (mul_pos (show (0:ℝ) < 500 by norm_num) mp) tp
  rw [← u,← v]
  simp only [diagonal]
  exact ⟨by linarith only [pos,lo],by linarith only [h.spans.2.2.1,lo]⟩

theorem Realizes.caps (h : s.Realizes b M d i) (mp : 0 < M) (tp : 0 < b.t d) :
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

theorem Realizes.window (h : s.Realizes b M d i) (mp : 0 < M) (tp : 0 < b.t d)
    (m : Margin M (b.t d) (s.base r) (s.last r) x) (hit : y ∈ square (b.t d) x) :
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

end Piece
end VertexDecision.DiskStrict

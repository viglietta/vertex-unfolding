import VertexDecision.Stations

noncomputable section
namespace VertexDecision.Trace
open VertexDecision.Array Flare Slide

variable {n m L : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ}
  {F W : Bodies} {p : Map} {i j : ℕ}

structure Braced (s : ℝ) (L : ℕ) (F W : Bodies) : Prop where
  initial : Parallel (F 0 0)
  row : ∀ i < L, ∀ j ≤ L, Mount s (.across i j) (F i j) (F (i+1) j)
  col : ∀ j < L, Mount s (.rise 0 j) (F 0 j) (F 0 (j+1))
  half : ∀ i < L, ∀ j < L, Mount s (.rise (i+1) j) (F (i+1) j) (W i j)

theorem Braced.span (g : Braced s L F W) (h : Tiny s) : Span s F L := by
  refine ⟨g.initial,?_,?_⟩
  · intro j b
    exact (g.col j b).read h.1 h.sm
  · intro i a j b
    exact (g.row i a j b).read h.1 h.sm

theorem braces (h : Tiny s) (r : Scale s k) (sl : Slides p L) (b : Local p L k) :
    Braced s L (bodies p) (bodies (extra p)) := by
  refine ⟨(r.frame b sl).tree.1,?_,?_,?_⟩
  · intro i ai j aj
    have ey := sl.2 i ai j aj
    apply mount h
    · simp only [Near,Prod.fst_sub,Prod.snd_sub,sl.x _ _ ai aj,sl.x _ _ ai.le aj,ey,
        sub_self,abs_zero]
      exact ⟨(b i ai).1.trans r.fit,by positivity⟩
    · change dot2 N _ = 0
      simp [dot2,N,ey]
  · intro j e
    have ex := sl.1 _ (Nat.zero_le _) _ e
    apply mount h
    · simp only [Near,Prod.fst_sub,Prod.snd_sub,ex,sub_self,abs_zero]
      exact ⟨by positivity,(b j e).2.trans r.fit⟩
    · change dot2 E _ = 0
      simp [dot2,E,ex]
  · intro i ai j aj
    apply mount h
    · rw [extra_step sl ai aj.le]
      exact ⟨by simp; positivity,(b i ai).1.trans r.fit⟩
    · change dot2 E _ = 0
      rw [extra_step sl ai aj.le]
      simp [dot2,E]

theorem relative (f : Frame s F L) (a : i < L) (b : j ≤ L) :
    shifts F (i+1) j - shifts F i j = (xx (shifts F) i,0) := by
  ext <;> simp [xx,f.slides.2 i a j b,f.slides.x _ _ a b,f.slides.x _ _ a.le b]

theorem opposite_corner (f : Frame s F L) (a : i < L) (b : j < L) :
    Near (1/20) (shifts F (i+1) (j+1) - shifts F i j) := by
  change Near _ (delta _ _ _)
  rw [f.slides.diff a b]
  exact ⟨(f.difference _ a).1.trans (by norm_num),(f.difference _ b).2.trans (by norm_num)⟩

theorem around_cell (r : Scale s k) (b : Board Q F W s k)
    (a : i < n+3*m) (d : j < n+3*m) :
    let z := shifts W i j
    let l := shifts F i j
    let t := shifts F (i+1) (j+1)
    z.1 = t.1 ∧ proj l = proj z ∧
      (i+1 < n+3*m → Near (1/20) (shifts F (i+2) (j+1) - z)) := by
  have f := b.frame r
  have s₁ := f.slides.1 _ a j d
  have l := f.slides.2 _ a j d.le
  have m₁ := abs_le.mp ((f.tree.dx a d.le).trans r.drift)
  have m₂ := abs_le.mp ((f.tree.dy a.le d).trans r.drift)
  obtain ⟨edge,_,g⟩ := b.cells i a j d
  obtain ⟨_,u,v⟩ := vertical (f.tree.body (i+1) j a d.le).1 edge
  change (shifts W i j).1 = (shifts F (i+1) j).1 at u
  change |(shifts W i j).2-(shifts F (i+1) j).2| ≤ _ at v
  have h := abs_le.mp (v.trans r.drift)
  refine ⟨u.trans s₁.symm,g.projection ?_,?_⟩
  · simp only [shifts,Near,Prod.fst_sub,Prod.snd_sub,abs_le] at *
    constructor <;> constructor <;> linarith
  · intro y
    have l₁ := f.slides.2 _ a _ d
    have l₂ := f.slides.2 _ y _ d
    have m₃ := abs_le.mp ((f.tree.dx y d).trans r.drift)
    simp only [Near,Prod.fst_sub,Prod.snd_sub,abs_le]
    constructor <;> constructor <;> linarith

end VertexDecision.Trace

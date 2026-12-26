import VertexDecision.Schedule

noncomputable section
namespace VertexDecision.Array
open Flare Slide

variable {n m L i j : ℕ} {s k : ℝ} {F W : Bodies} {p : Map}

def lowerCell (F W : Bodies) (s : ℝ) (i j : ℕ) :=
  tether s N E (F (i+1) j) (W i j) ∧
  Tie N E (shifts W i j) (shifts F (i+1) (j+1)) ∧
  Tie (E+N) N (shifts F i j) (shifts W i j)

def upperCell (F W : Bodies) (i j : ℕ) :=
  Tie (E+N) N (shifts W i j) (shifts F (i+2) (j+1))

def Task.activate (F W : Bodies) (k : ℝ) : Task → Prop
  | .unit i => fixedStop k (xx (shifts F) i)
  | .diagonal i j => slant F i j
  | .sum i j => upperCell F W i j
  | .bar i j long => rod (shifts F) i j (if long then k else 0)

structure Board (Q : Fin m → Equation (Fin n)) (F W : Bodies) (s k : ℝ) : Prop where
  spine : Span s F (n+3*m)
  cells : ∀ i < n+3*m, ∀ j < n+3*m, lowerCell F W s i j
  range : ∀ i : Fin n, lowerStop (k/2) (xx (shifts F) i.val) ∧
    upperStop (2*k) (xx (shifts F) i.val) ∧ slant F i.val i.val
  tasks : ∀ t ∈ schedule Q, t.activate F W k

variable {Q : Fin m → Equation (Fin n)}

theorem Board.frame (r : Scale s k) (b : Board Q F W s k) : Frame s F (n+3*m) := by
  refine ⟨r.drift,b.spine,?_⟩
  rintro (_|i) a j hj h
  · exact (h rfl).elim
  obtain ⟨t,v,_⟩ := b.cells i a j hj
  exact .inr ⟨W i j,t,v⟩

theorem Board.sound (r : Scale s k) (b : Board Q F W s k) : Satisfiable Q := by
  have g := b.frame r
  refine read (p := shifts F) r.positive r.tiny ⟨g.slides,?_,g.difference,?_⟩
  · intro i
    have h : i.val < n+3*m := by omega
    obtain ⟨u,v,w⟩ := b.range i
    exact ⟨u.le,v.le,g.one h h w⟩
  · apply (schedule_iff _ _ _).mp
    intro t ht
    have h := b.tasks t ht
    have c := legal Q ht
    cases t with
    | unit i => exact fixedStop.eq h
    | diagonal i j => exact g.one c.1 c.2 h
    | sum i j =>
      have a : i+1 < n+3*m ∧ j < n+3*m := c
      obtain ⟨e,u,v⟩ := b.cells i (by omega) j a.2
      exact g.two a.1 a.2 ⟨W i j,e,u,v,h⟩
    | bar => exact h

def extra (p : Map) : Map := fun i j => ((p (i+1) j).1,(p (i+1) j).1-proj (p i j))

theorem extra_proj (p : Map) (i j : ℕ) : proj (extra p i j) = proj (p i j) := by
  simp [extra,proj]

theorem extra_step (sl : Slides p L) (a : i < L) (b : j ≤ L) :
    extra p i j - p (i+1) j = (0,xx p i) := by
  simp only [extra,proj,xx,sl.x _ _ a b,sl.x _ _ a.le b]
  ext <;> simp [sl.2 i a j b,sl.x _ _ a b]
  ring

theorem lower_fill (r : Scale s k) (loc : Local p L k) (sl : Slides p L)
    (a : i < L) (b : j < L) : lowerCell (bodies p) (bodies (extra p)) s i j := by
  unfold lowerCell
  rw [shifts_bodies,shifts_bodies]
  refine ⟨v_tether r.pos r.small ?_ rfl,vpair (sl.1 _ a j b).symm,diagpair (extra_proj _ _ _).symm⟩
  rw [extra_step sl a b.le]
  exact ⟨by simp; positivity,(loc i a).1.trans r.fit⟩

theorem activate {t : Task} (e : t.test p k) :
    t.activate (bodies p) (bodies (extra p)) k := by
  cases t with
  | unit i =>
    change xx p i = k at e
    change fixedStop k (xx (shifts (bodies p)) i)
    rw [shifts_bodies,e]
    have z := bound_pair (x := k) (t := k) (by norm_num)
    exact ⟨z.1 le_rfl,z.2 le_rfl⟩
  | diagonal => exact slant_of_diag e
  | sum i j =>
    obtain ⟨w,_,_,u,v⟩ := e
    simp only [Task.activate,upperCell,shifts_bodies]
    exact diagpair ((extra_proj _ _ _).trans (u.trans v))
  | bar => simp only [Task.activate,shifts_bodies]; exact e

theorem build_board (r : Scale s k) (h : Layout Q p k) (loc : Local p (n+3*m) k) :
    Board Q (bodies p) (bodies (extra p)) s k := by
  obtain ⟨sl,lim,_,t⟩ := h
  refine ⟨(r.frame loc sl).tree,fun _ a _ b => lower_fill r loc sl a b,?_,
    fun _ ht => activate ((schedule_iff Q _ _).mpr t _ ht)⟩
  intro i
  rw [shifts_bodies]
  obtain ⟨a,b,d⟩ := lim i
  refine ⟨(bound_pair ?_).1 a,(bound_pair ?_).2 b,slant_of_diag d⟩ <;>
    rw [abs_le] <;> constructor <;> linarith [r.tiny,r.positive]

theorem board_iff (Q : Fin m → Equation (Fin n)) (r : Scale s k) :
    Satisfiable Q ↔ ∃ F W, Board Q F W s k := by
  constructor
  · intro h
    obtain ⟨p,g,l,_⟩ := realize r.positive r.tiny h
    exact ⟨_,_,build_board r g l⟩
  · rintro ⟨_,_,b⟩
    exact b.sound r

end VertexDecision.Array

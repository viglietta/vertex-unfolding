import VertexDecision.Grid
import VertexDecision.Slide

noncomputable section
namespace VertexDecision.Array
open Flare Slide

abbrev Pose := V2 → V2
abbrev Bodies := ℕ → ℕ → Pose

def shift (f : Pose) := f 0

def Parallel (f : Pose) := ∀ z, f z = z + shift f

def tether (s : ℝ) (t w : V2) (f g : Pose) :=
  ∃ p u v c o D R, Tether s p u v ∧ Slide.Across t w s p u v c D R ∧
    ∀ z, g z = f (o + move s p u v (z-o))

variable {s : ℝ} {f g : Pose}

private theorem transport {v o : V2} (h : Parallel f)
    (rel : ∀ z, g z = f (o + ((z-o)+v))) :
    Parallel g ∧ shift g = shift f + v := by
  have eq (z : V2) : g z = z + (shift f + v) := by rw [rel,h]; abel
  have sh : shift g = shift f + v := by simp [shift,eq]
  exact ⟨fun z => by rw [eq,sh],sh⟩

theorem horizontal (h : Parallel f) (t : tether s E N f g) :
    Parallel g ∧ (shift g).2 = (shift f).2 ∧ |(shift g).1 - (shift f).1| ≤ 5*s^2 := by
  obtain ⟨p,u,v,c,o,D,R,k,a,r⟩ := t
  obtain ⟨_,_,m⟩ := k.horizontal a
  obtain ⟨g0,g1⟩ := transport (g := g) (v := (p.1,0)) (o := o) h (fun z => by rw [r,m])
  refine ⟨g0,?_⟩
  rw [g1]
  simp only [Prod.fst_add,Prod.snd_add,add_zero,add_sub_cancel_left,true_and]
  nlinarith [k.shift.1]

theorem vertical (h : Parallel f) (t : tether s N E f g) :
    Parallel g ∧ (shift g).1 = (shift f).1 ∧ |(shift g).2 - (shift f).2| ≤ 5*s^2 := by
  obtain ⟨p,u,v,c,o,D,R,k,a,r⟩ := t
  obtain ⟨_,_,m⟩ := k.vertical a
  obtain ⟨g0,g1⟩ := transport (g := g) (v := (0,p.2+2*s^2)) (o := o) h (fun z => by rw [r,m])
  refine ⟨g0,?_⟩
  rw [g1]
  simp only [Prod.fst_add,Prod.snd_add,add_zero,add_sub_cancel_left,true_and]
  nlinarith [k.shift.2,abs_add_le p.2 (2*s^2),abs_of_nonneg (show 0 ≤ 2*s^2 by positivity)]

def Tie (t w : V2) (a b : V2) :=
  ∃ c d : V2, Front c t w (c+(b-a)) ∧ Front d t (-w) (d+(b-a))

def Span (s : ℝ) (F : Bodies) (m : ℕ) :=
  Parallel (F 0 0) ∧
  (∀ j < m, tether s N E (F 0 j) (F 0 (j+1))) ∧
  (∀ i < m, ∀ j ≤ m, tether s E N (F i j) (F (i+1) j))

def shifts (F : Bodies) : Map := fun i j => shift (F i j)

variable {m : ℕ} {F : Bodies}

theorem Span.row (h : Span s F m) (j : ℕ) (hj : j ≤ m) :
    Parallel (F 0 j) ∧ (shifts F 0 j).1 = (shifts F 0 0).1 ∧
    |(shifts F 0 j).2 - (shifts F 0 0).2| ≤ j*(5*s^2) := by
  induction j with
  | zero => exact ⟨h.1,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨p,x,y⟩ := ih (by omega)
    obtain ⟨a,b,c⟩ := vertical p (h.2.1 j hj)
    refine ⟨a,b.trans x,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ (shifts F 0 j).2 _).trans (by
      rw [add_comm]; exact add_le_add y c)

theorem Span.body (h : Span s F m) (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
    Parallel (F i j) ∧ (shifts F i j).2 = (shifts F 0 j).2 ∧
    |(shifts F i j).1 - (shifts F 0 0).1| ≤ i*(5*s^2) := by
  induction i with
  | zero =>
    have a := h.row _ hj
    exact ⟨a.1,rfl,by rw [a.2.1]; simp⟩
  | succ i ih =>
    obtain ⟨p,y,x⟩ := ih (by omega)
    obtain ⟨a,b,c⟩ := horizontal p (h.2.2 i hi j hj)
    refine ⟨a,b.trans y,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ (shifts F i j).1 _).trans (by
      rw [add_comm]; exact add_le_add x c)

theorem Span.dx (h : Span s F m) {i j : ℕ} (a : i < m) (b : j ≤ m) :
    |(shifts F (i+1) j).1 - (shifts F i j).1| ≤ 5*s^2 :=
  (horizontal (h.body _ _ a.le b).1 (h.2.2 i a j b)).2.2

theorem Span.dy (h : Span s F m) {i j : ℕ} (a : i ≤ m) (b : j < m) :
    |(shifts F i (j+1)).2 - (shifts F i j).2| ≤ 5*s^2 := by
  rw [(h.body _ _ a b).2.1,(h.body _ _ a b.le).2.1]
  exact (vertical (h.row _ b.le).1 (h.2.1 j b)).2.2

variable {a b : V2}

theorem Tie.vert (v : Near (1/20) (b-a)) (t : Tie N E a b) : b.1 = a.1 := by
  obtain ⟨c,d,l,r⟩ := t
  have x := l.east (by rw [add_sub_cancel_left]; exact v)
  have y := r.west (by rw [add_sub_cancel_left]; exact v)
  simp only [Prod.fst_add,Prod.fst_sub] at x y
  linarith

theorem Tie.projection (v : Near (1/20) (b-a)) (t : Tie (E+N) N a b) :
    proj a = proj b := by
  obtain ⟨c,d,l,r⟩ := t
  have z := diagonal v l r
  simp only [Prod.fst_sub,Prod.snd_sub] at z
  unfold proj
  linarith

end VertexDecision.Array

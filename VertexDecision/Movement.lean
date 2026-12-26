import VertexDecision.CarrierTree
import VertexDecision.Wiring

noncomputable section
namespace VertexDecision.Trace
open VertexDecision.Array Flare

variable {n m L : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ}
  {F W : Bodies} {v w : Node} {A : Plans} {p q : Pt}

def dx (F : Bodies) (i : ℕ) := (shifts F i 0).1
def dy (F : Bodies) (i : ℕ) := (shifts F 0 i).2

theorem telescope {f : ℕ → ℝ} (h : ∀ i < L, |f (i+1)-f i| ≤ 1)
    {i j : ℕ} (a : i ≤ L) (b : j ≤ L) : |f i-f j| ≤ |(i:ℝ)-j| := by
  have along {x y : ℕ} (lo : x ≤ y) (hi : y ≤ L) :
      |f x-f y| ≤ (y:ℝ)-x := by
    induction y,lo using Nat.le_induction with
    | base => simp
    | succ y xy ih =>
      have z := h y hi
      rw [abs_sub_comm] at z
      have k := abs_sub_le (f x) (f y) (f (y+1))
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  rcases le_total i j with e|e
  · rw [abs_sub_comm (i:ℝ)]
    exact (along e b).trans (le_abs_self _)
  · rw [abs_sub_comm (f i)]
    exact (along e a).trans (le_abs_self _)

structure Deltas (F W : Bodies) (L : ℕ) : Prop where
  x : ∀ i < L, |dx F (i+1)-dx F i| ≤ 1
  y : ∀ i < L, |dy F (i+1)-dy F i| ≤ 1
  col : ∀ v : Node, v.used L → (shift (body F W v)).1 = dx F v.col
  row : ∀ v : Node, v.used L → |(shift (body F W v)).2-dy F v.row| ≤ 1

theorem small_steps (r : Scale s k) (b : Board Q F W s k) :
    Deltas F W (n+3*m) := by
  have f := b.frame r
  refine ⟨fun i h => (f.difference i h).1.trans (by norm_num),
    fun i h => (f.difference i h).2.trans (by norm_num),?_,?_⟩
  · intro v h
    rcases v with ⟨i,j⟩|⟨i,j⟩
    · exact f.slides.x i j h.1 h.2
    · obtain ⟨t,_,_⟩ := b.cells i h.1 j h.2
      have g := vertical (f.tree.body (i+1) j h.1 (Nat.le_of_lt h.2)).1 t
      exact g.2.1.trans (f.slides.x (i+1) j h.1 (Nat.le_of_lt h.2))
  · intro v h
    rcases v with ⟨i,j⟩|⟨i,j⟩
    · change |(shifts F i j).2-(shifts F 0 j).2| ≤ 1
      rw [f.slides.y i j h.1 h.2]
      simp
    · obtain ⟨t,_,_⟩ := b.cells i h.1 j h.2
      have g := vertical (f.tree.body (i+1) j h.1 (Nat.le_of_lt h.2)).1 t
      change |(shift (W i j)).2-(shifts F 0 j).2| ≤ 1
      rw [← f.slides.y (i+1) j h.1 (Nat.le_of_lt h.2)]
      exact g.2.2.trans (r.drift.trans (by norm_num))

theorem Node.limits (h : v.used L) : v.col ≤ L ∧ v.row ≤ L := by
  cases v <;> simp only [Node.col,Node.row,Node.used] at h ⊢ <;> omega

theorem travel_box (h : Deltas F W L) (a : v.used L) (b : w.used L) :
    let z := shift (body F W v) - shift (body F W w)
    |z.1| ≤ |(v.col:ℝ)-w.col| + 2 ∧ |z.2| ≤ |(v.row:ℝ)-w.row| + 2 := by
  simp only [Prod.fst_sub,Prod.snd_sub,h.col v a,h.col w b]
  obtain ⟨x,y⟩ := Node.limits a
  obtain ⟨t,u⟩ := Node.limits b
  have h₁ := telescope h.x x t
  have h₂ := abs_le.mp (telescope h.y y u)
  have h₃ := abs_le.mp (h.row v a)
  have h₄ := abs_le.mp (h.row w b)
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem location (h : p ∈ carrier L A v) :
    |p.1-20480*(v.col:ℤ)| ≤ 30000 ∧ |p.2-20480*(v.row:ℤ)| ≤ 30000 := by
  have f := carrier_size h
  cases v <;> simp only [near,Node.origin,Node.Y,anchor,Node.col,Node.row,abs_lt,abs_le] at f ⊢
    <;> omega

theorem after_move {a b : ℤ} {i j : ℕ} {t : ℝ}
    (l : |a-20480*(i:ℤ)| ≤ 30000) (m : |b-20480*(j:ℤ)| ≤ 30000)
    (e : |t| ≤ |(i:ℝ)-j|+2) (c : |2*(a:ℝ)-2*(b:ℝ)+t| < 80) : |a-b| < 44 := by
  have x : |(a:ℝ)-20480*(i:ℝ)| ≤ 30000 := by exact_mod_cast l
  have y : |(b:ℝ)-20480*(j:ℝ)| ≤ 30000 := by exact_mod_cast m
  rw [abs_le] at x y e
  rw [abs_lt] at c
  have lim : |(a:ℝ)-(b:ℝ)| < 44 := by
    rw [abs_lt]
    rcases le_total (i:ℝ) j with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at e
      constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at e
      constructor <;> linarith
  exact_mod_cast lim

def moved (F W : Bodies) (v : Node) (p : Pt) := center p + shift (body F W v)

theorem clearance (h : Deltas F W L) (a : v.used L) (b : w.used L) (diff : v ≠ w)
    (x : p ∈ carrier L A v) (y : q ∈ carrier L A w) :
    ¬ Slide.Near 79 (moved F W v p - moved F W w q) := by
  intro e
  have u := travel_box h a b
  apply carrier_apart diff x y
  simp only [moved,center,Slide.Near,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,abs_le] at e
  constructor
  · apply after_move (location x).1 (location y).1 u.1
    simp only [abs_lt,Prod.fst_sub]; constructor <;> linarith
  · apply after_move (location x).2 (location y).2 u.2
    simp only [abs_lt,Prod.snd_sub]; constructor <;> linarith

end VertexDecision.Trace

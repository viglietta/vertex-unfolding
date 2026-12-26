import VertexDecision.Reader

noncomputable section
namespace VertexDecision.Array
open Flare Slide

variable {s k : ℝ} {n m : ℕ} {F : Bodies}

def upperStop (t x : ℝ) := ∃ c q : V2, Front c N (-E) q ∧
  q.1-c.1 = x-t ∧ Near (1/20) (q-c)
def lowerStop (t x : ℝ) := ∃ c q : V2, Front c N E q ∧
  q.1-c.1 = x-t ∧ Near (1/20) (q-c)

def fixedStop (t x : ℝ) := lowerStop t x ∧ upperStop t x

theorem upperStop.le {x : ℝ} (h : upperStop k x) : x ≤ k := by
  obtain ⟨c,q,a,b,d⟩ := h
  exact scalar_upper a b d

theorem lowerStop.le {x : ℝ} (h : lowerStop k x) : k ≤ x := by
  obtain ⟨c,q,a,b,d⟩ := h
  exact scalar_lower a b d

theorem fixedStop.eq {x : ℝ} (h : fixedStop k x) : x = k :=
  le_antisymm h.2.le h.1.le

def vertPair (s : ℝ) (F : Bodies) (i j : ℕ) :=
  Tie N E (shifts F i j) (shifts F i (j+1)) ∨
  ∃ w, tether s N E (F i j) w ∧ Tie N E (shift w) (shifts F i (j+1))

def slant (F : Bodies) (i j : ℕ) :=
  Tie (E+N) N (shifts F i j) (shifts F (i+1) (j+1))

def crossing (s : ℝ) (F : Bodies) (i j : ℕ) :=
  ∃ w, tether s N E (F (i+1) j) w ∧
    Tie N E (shift w) (shifts F (i+1) (j+1)) ∧
    Tie (E+N) N (shifts F i j) (shift w) ∧
    Tie (E+N) N (shift w) (shifts F (i+2) (j+1))

structure Frame (s : ℝ) (F : Bodies) (m : ℕ) : Prop where
  size : 5*s^2 ≤ 1/10000000
  tree : Span s F m
  columns : ∀ i ≤ m, ∀ j < m, i ≠ 0 → vertPair s F i j

namespace Frame

variable (fr : Frame s F m)
include fr

theorem column {i j : ℕ} (a : i ≤ m) (b : j < m) :
    (shifts F i (j+1)).1 = (shifts F i j).1 := by
  induction i with
  | zero => exact ((fr.tree.row _ b).2.1).trans (fr.tree.row _ b.le).2.1.symm
  | succ i ih =>
    have u := abs_le.mp ((fr.tree.dx a b.le).trans fr.size)
    have v := abs_le.mp ((fr.tree.dx a b).trans fr.size)
    have w := abs_le.mp ((fr.tree.dy a b).trans fr.size)
    have eq := ih (by omega)
    rcases fr.columns _ a j b (by omega) with pair|⟨t,edge,pair⟩
    · apply pair.vert
      simp only [Near,Prod.fst_sub,Prod.snd_sub,abs_le]
      constructor <;> constructor <;> linarith
    obtain ⟨_,x,y⟩ := vertical (fr.tree.body _ _ a b.le).1 edge
    change (shift t).1 = (shifts F (i+1) j).1 at x
    change |(shift t).2 - (shifts F (i+1) j).2| ≤ _ at y
    have z := abs_le.mp (y.trans fr.size)
    rw [← x]
    apply pair.vert
    simp only [Near,Prod.fst_sub,Prod.snd_sub,abs_le]
    constructor <;> constructor <;> linarith

theorem slides : Slides (shifts F) m := by
  refine ⟨fun _ a _ b => fr.column a b,?_⟩
  intro i a j b
  exact ((fr.tree.body _ _ a b).2.1).trans (fr.tree.body _ _ a.le b).2.1.symm

theorem difference (i : ℕ) (a : i < m) :
    |xx (shifts F) i| ≤ 1/10000000 ∧ |yy (shifts F) i| ≤ 1/10000000 :=
  ⟨(fr.tree.dx a (Nat.zero_le _)).trans fr.size,(fr.tree.dy (Nat.zero_le _) a).trans fr.size⟩

theorem one {i j : ℕ} (a : i < m) (b : j < m) (pair : slant F i j) :
    diag (shifts F) i j := by
  apply Tie.projection _ pair
  change Near (1/20) (delta (shifts F) i j)
  rw [fr.slides.diff a b]
  exact ⟨(fr.difference i a).1.trans (by norm_num),(fr.difference j b).2.trans (by norm_num)⟩

theorem two {i j : ℕ} (a : i+1 < m) (b : j < m) (pair : crossing s F i j) :
    across (shifts F) i j := by
  obtain ⟨w,edge,_,u,v⟩ := pair
  obtain ⟨_,x,y⟩ := vertical (fr.tree.body _ _ a.le b.le).1 edge
  change (shift w).1 = (shifts F (i+1) j).1 at x
  change |(shift w).2 - (shifts F (i+1) j).2| ≤ _ at y
  have z := abs_le.mp (y.trans fr.size)
  have l := abs_le.mp ((fr.tree.dx (by omega : i < m) b.le).trans fr.size)
  have r := abs_le.mp ((fr.tree.dx a b).trans fr.size)
  have ex := fr.column a.le b
  have ey := fr.slides.2 i (by omega) j b.le
  have ey' := fr.slides.2 _ a _ b
  have d := abs_le.mp ((fr.tree.dy a.le b).trans fr.size)
  refine ⟨shift w,x.symm,x.trans ex.symm,u.projection ?_,v.projection ?_⟩ <;>
    simp only [Near,Prod.fst_sub,Prod.snd_sub,abs_le] <;>
    constructor <;> constructor <;> linarith

end Frame

def Equation.sensors (F : Bodies) (s k : ℝ) (j : Fin m) : Equation (Fin n) → Prop :=
  let r := n+3*j.val
  fun q => match q with
  | .one i => fixedStop k (xx (shifts F) i.val)
  | .add i l z => slant F r i.val ∧ slant F (r+1) l.val ∧ slant F z.val r ∧ crossing s F r r
  | .inv i l => slant F i.val r ∧ slant F (r+2) l.val ∧ crossing s F r r ∧
      slant F r (r+1) ∧ crossing s F (r+1) (r+1) ∧
      rod (shifts F) r (r+2) k ∧ rod (shifts F) (r+1) (r+2) 0

theorem inspect (fr : Frame s F (n+3*m)) (j : Fin m) (q : Equation (Fin n))
    (h : q.sensors F s k j) : q.stations (shifts F) k j := by
  have h0 : n+3*j.val < n+3*m := by omega
  have h1 : n+3*j.val+1 < n+3*m := by omega
  have h2 : n+3*j.val+2 < n+3*m := by omega
  have hi (i : Fin n) : i.val < n+3*m := by omega
  cases q with
  | one => exact fixedStop.eq h
  | add i l z =>
    obtain ⟨a,b,c,d⟩ := h
    exact ⟨fr.one h0 (hi i) a,fr.one h1 (hi l) b,fr.one (hi z) h0 c,fr.two h1 h0 d⟩
  | inv i l =>
    obtain ⟨a,b,c,d,e,f⟩ := h
    exact ⟨fr.one (hi i) h0 a,fr.one h2 (hi l) b,fr.two h1 h0 c,fr.one h0 h1 d,fr.two h2 h1 e,f⟩

theorem sensors_sound (E : Fin m → Equation (Fin n)) (hk : 0 < k) (tiny : k ≤ 1/100000000)
    (fr : Frame s F (n+3*m))
    (bounds : ∀ i : Fin n, lowerStop (k/2) (xx (shifts F) i.val) ∧
      upperStop (2*k) (xx (shifts F) i.val) ∧ slant F i.val i.val)
    (all : ∀ j, (E j).sensors F s k j) : Satisfiable E := by
  refine read (p := shifts F) hk tiny ⟨fr.slides,?_,fr.difference,fun j => inspect fr j _ (all j)⟩
  intro i
  have h : i.val < n+3*m := by omega
  exact ⟨(bounds i).1.le,(bounds i).2.1.le,fr.one h h (bounds i).2.2⟩

end VertexDecision.Array

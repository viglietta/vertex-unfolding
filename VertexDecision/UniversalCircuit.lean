import VertexDecision.UniversalRod
import VertexDecision.Uniform

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build Slide
open VertexDecision.Array (Parallel Bodies Scale Span shifts shift Equation schedule)

variable {F : Type} {D : Board F} {M : F → Motion} {d s lo hi : ℝ}
    {a b : F} {n m : ℕ} {Q : Fin m → Equation (Fin n)}

def Stops (D : Board F) (d : ℝ) (a b : F) (lo hi : ℝ) :=
  ∃ x y : V2, Probe D d a b x (x-((lo,0) : V2)) N E ∧
    Probe D d a b y (y-((hi,0) : V2)) N (-E)

theorem Stops.read (t : Stops D d a b lo hi) (h : Study D d M)
    (f : Parallel (M a).go) (r : VertexDecision.Array.tether s E N (M a).go (M b).go)
    (sm : s ≤ 1/10000) (pos : 0 < s) (l : |lo| ≤ 1/1000) (u : |hi| ≤ 1/1000) :
    let z := (shift (M b).go).1-(shift (M a).go).1
    VertexDecision.Array.lowerStop lo z ∧ VertexDecision.Array.upperStop hi z := by
  obtain ⟨x,y,i,j⟩ := t
  obtain ⟨g,a₀,a₁⟩ := VertexDecision.Array.horizontal f r
  simp only [shift,Motion.go_zero] at a₀ a₁ ⊢
  have e (c : V2) (k : ℝ) (b₀ : |k| ≤ 1/1000) :
      let q := c - ((k,0) : V2) + ((M b).shift - (M a).shift)
      q.1-c.1 = (M b).shift.1-(M a).shift.1-k ∧ Near (1/20) (q-c) := by
    have lim := (Scale.fourth pos sm).drift
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Near,abs_le] at a₁ b₀ ⊢
    exact ⟨by ring,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  exact ⟨⟨x,_,i.parallel h f g,e x lo l⟩,⟨y,_,j.parallel h f g,e y hi u⟩⟩

abbrev MapAt (F : Type) := ℕ → ℕ → F

def rows (M : F → Motion) (P : MapAt F) : Bodies := fun i j => (M (P i j)).go

def job (D : Board F) (d k : ℝ) (A B : MapAt F) : VertexDecision.Array.Task → Prop
  | .unit i => Stops D d (A i 0) (A (i+1) 0) k k
  | .diagonal i j => Gauge D d (A i j) (A (i+1) (j+1)) (E+N) N
  | .sum i j => Gauge D d (B i j) (A (i+2) (j+1)) (E+N) N
  | .bar i j long => Rod D d (A i j) (A (i+1) (j+1)) (if long then k else 0)

structure Circuit (D : Board F) (d s : ℝ) (Q : Fin m → Equation (Fin n)) where
  A : MapAt F
  B : MapAt F
  scale : 0 < d
  pos : 0 < s
  sm : s ≤ 1/10000
  rise : ∀ j < n+3*m, Guide D d s (A 0 j) (A 0 (j+1)) N E
  along : ∀ i < n+3*m, ∀ j ≤ n+3*m, Guide D d s (A i j) (A (i+1) j) E N
  aux : ∀ i < n+3*m, ∀ j < n+3*m, Guide D d s (A (i+1) j) (B i j) N E
  column : ∀ i < n+3*m, ∀ j < n+3*m, Gauge D d (B i j) (A (i+1) (j+1)) N E
  slope : ∀ i < n+3*m, ∀ j < n+3*m, Gauge D d (A i j) (B i j) (E+N) N
  stops : ∀ i < n, Stops D d (A i 0) (A (i+1) 0) (s^4/2) (2*s^4)
  init : ∀ i < n, Gauge D d (A i i) (A (i+1) (i+1)) (E+N) N
  tasks : ∀ t ∈ schedule Q, job D d (s^4) A B t

namespace Circuit

variable (C : Circuit D d s Q)

theorem spine (h : Study D d M) (base : ∀ x, (M (C.A 0 0)).go x = x) :
    Span s (rows M C.A) (n+3*m) := by
  have init : Parallel (M (C.A 0 0)).go := by
    intro z
    rw [shift,base,base,add_zero]
  have col (j : ℕ) (lim : j ≤ n+3*m) : Parallel (M (C.A 0 j)).go := by
    induction j with
    | zero => exact init
    | succ j ih =>
      have v := ih (by omega)
      exact (VertexDecision.Array.vertical v ((C.rise j lim).read h v C.pos C.sm)).1
  refine ⟨init,fun j v => (C.rise j v).read h (col _ v.le) C.pos C.sm,?_⟩
  intro i l j r
  have line (k : ℕ) (lim : k ≤ n+3*m) : Parallel (M (C.A k j)).go := by
    induction k with
    | zero => exact col j r
    | succ k ih =>
      have v := ih (by omega)
      exact (VertexDecision.Array.horizontal v ((C.along k lim j r).read h v C.pos C.sm)).1
  exact (C.along i l j r).read h (line i l.le) C.pos C.sm

end Circuit
end VertexDecision.Universal

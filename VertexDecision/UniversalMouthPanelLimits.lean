import VertexDecision.UniversalMouthCuts
import VertexDecision.UniversalSupplyGap

noncomputable section
namespace VertexDecision.Universal.Mouth
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open Distance (samples sheetArea Routed)
open VertexDecision.Universal.Lattice (rate unit Exact station Pieces)
open Ten.Contact (compareCore rear)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (Lattice.rate u)} {M : Wire.Sheet u h Q → Motion}
    {z : Slot} {i : Fin 8} {t : Build.Test}

def PairCap (w P l r : V2) (S : Set V2) :=
  cap (-w) (P+l) (23/8) S ∧ cap w (P+r) (23/8) S

theorem span_core {v w P x : V2} {j k : ℝ} (a : Slide.Axes v w)
    (e : |j| ≤ 1) (f : |k| ≤ 1/10) (g : x ∈ compareCore j k (P+k • w) v w) :
    -(23/8:ℝ) ≤ dot2 w (x-P) ∧ dot2 w (x-P) ≤ 1 := by
  have val (s b : ℝ) : dot2 w (P+s • w+b • v-P) = s := by
    obtain ⟨_,nw,ortho⟩ := a
    simp [dot2,sq2] at nw ortho ⊢
    linear_combination s*nw+b*ortho
  have bound (s b : ℝ) (lo : -(23/8:ℝ) ≤ s) (hi : s ≤ 1) (eq : x = P+s • w+b • v) :
      -(23/8:ℝ) ≤ dot2 w (x-P) ∧ dot2 w (x-P) ≤ 1 := by
    rw [eq,val]
    exact ⟨lo,hi⟩
  simp only [compareCore,List.mem_cons,List.not_mem_nil,or_false] at g
  rw [abs_le] at e f
  rcases g with rfl|rfl|rfl|rfl
  · apply bound (-(23/8)) 0 le_rfl (by norm_num)
    ext <;> simp [rear] <;> ring
  · apply bound (k-j/10) (-(1/10)) (by linarith only [e,f]) (by linarith only [e,f])
    ext <;> simp <;> ring
  · apply bound (k+j/10) (1/10) (by linarith only [e,f]) (by linarith only [e,f])
    ext <;> simp <;> ring
  apply bound (k-2) 0 (by linarith only [f]) (by linarith only [f])
  ext <;> simp <;> ring

theorem core_caps {v w P l r : V2} {j k : ℝ} {qs : List XY} {Y : Motion} (hu : 0 < u)
    (a : Slide.Axes v w) (e : |j| ≤ 1) (f : |k| ≤ 1/10)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) r)
    (ex : Exact u qs (compareCore j k (P+k • w) v w))
    (move : ∀ x, Y.go x = x+l) : PairCap w P l r (Y.go '' samples u qs) := by
  have drift (p : V2) (n : Slide.Near (1/100) p) : |dot2 w p| ≤ 1/50 := by
    have b := unit_component a.2
    simp only [dot2]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul b.1 n.1 (abs_nonneg _) zero_le_one)
      (mul_le_mul b.2 n.2 (abs_nonneg _) zero_le_one)).trans (by norm_num)
  have c := (abs_le.mp (drift _ lo)).2
  have b := (abs_le.mp (drift _ hi)).1
  constructor
  all_goals
    rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    obtain ⟨x,hx,g⟩ := ex.only hq
    rw [g.read_eq hu,move]
    have y := span_core a e f hx
    simp [dot2] at c b y ⊢
    linarith only [c,b,y]

end VertexDecision.Universal.Mouth

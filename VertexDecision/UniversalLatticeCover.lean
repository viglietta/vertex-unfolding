import VertexDecision.UniversalLatticeControls
import VertexDecision.UniversalWriteClear

noncomputable section
namespace VertexDecision.Universal.Lattice
open Flare Trace

variable {u a b : ℤ} {r s : ℝ} {p q : XY} {x y : V2}

open Ten.Contact (compareAt compareCore compare_keeps comparison_spread rear transverseAxis panel_axes)
open UniversalWrite (Spread hull_bound)

def read (u : ℤ) (p : XY) : V2 := (unit u)⁻¹ • realPt p
def shifted (u : ℤ) (l : List XY) (b : V2) : Set V2 :=
  {v | ∃ p ∈ l, read u p + b = v}

theorem At.read_eq (h : At u p x) (hu : 0 < u) : read u p = x := by
  rw [read,h.real,inv_smul_smul₀ (unit_pos hu).ne']

theorem Exact.translate {z : List XY} {w : List V2} (e : Exact u z w)
    (hu : 0 < u) (b : V2) :
    shifted u z b = {q | ∃ p ∈ w, p+b=q} := by
  ext v
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨y,hy,f⟩ := e.only hp
    exact ⟨_,hy,by rw [f.read_eq hu]⟩
  rintro ⟨x,hx,rfl⟩
  have g : unit u • x ∈ z.map realPt := e.mem_iff.mpr (List.mem_map_of_mem hx)
  obtain ⟨p,hp,k⟩ := List.mem_map.mp g
  exact ⟨p,hp,by rw [At.read_eq (show At u p x from k) hu]⟩

theorem Exact.compare {z : List XY} {d δ j t : ℝ} {v w p : V2}
    (e : Exact u z (compareCore j t p v w)) (hu : 0 < u) (b : V2)
    (h : Ten.End.Range d δ) (sm : |t| ≤ 2*δ^2) (ax : Slide.Axes v w) :
    shifted u z b ⊆ convexHull ℝ (compareAt d δ j t (p+b) v w) := by
  rw [e.translate hu]
  rintro _ ⟨x,hx,rfl⟩
  apply compare_keeps h _ sm ax
  simp only [compareCore,rear,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
  rcases hx with rfl|rfl|rfl|rfl
  · left; abel
  · right; left; abel
  · right; right; left; abel
  right; right; right; abel

theorem rise_bound (u : ℤ) (t : Build.Test) :
    |t.rise (rate u^4)| ≤ 2*(rate u^2)^2 := by
  have w : (rate u^2)^2 = rate u^4 := by ring
  rw [w]
  cases t <;> simp only [Build.Test.rise,abs_le] <;> constructor <;>
    linarith only [show 0 ≤ rate u^4 by positivity]

theorem lift_spread {A B E F : Set V2} {a b : V2} (h : Spread A B a b)
    (e : E ⊆ convexHull ℝ A) (f : F ⊆ convexHull ℝ B) : Spread E F a b := by
  obtain ⟨n,r,p,x,y⟩ := h.line
  refine ⟨n,r,p,fun _ hz => hull_bound x (e hz),?_⟩
  intro z hz
  have k := hull_bound (n:=-n) (r:=-r) (A:=B)
    (fun t ht => by have k := y t ht; simp [dot2] at k ⊢; linarith only [k]) (f hz)
  simp [dot2] at k ⊢
  linarith

theorem panel_cover {d : ℝ} (hu : 0 < u) (z : Slot) (i : Fin 8) (t : Build.Test)
    (range : Ten.End.Range d (rate u^2)) (b c : V2) :
    let j : ℝ := Ten.Contact.incline i t
    let P := Trace.focus z i
    let v := transverseAxis z i
    let w := inward z i
    let h := t.rise (rate u^4)
    let A := (panel u z i t).data
    let S := compareAt d (rate u^2) j 0 (P+b) v w
    let T := compareAt d (rate u^2) j h (P-h • w+c) (-v) (-w)
    shifted u (A.corners false) b ⊆ convexHull ℝ S ∧
    shifted u (A.corners true) c ⊆ convexHull ℝ T ∧
    (dot2 (w-j • v) (P+b) ≤ dot2 (w-j • v) (P-h • w+c) →
      Spread S T 0 w ∧ Spread (shifted u (A.corners false) b) (shifted u (A.corners true) c) 0 w) := by
  intro j P v w h A S T
  have ax := panel_axes z i
  have lo : |(0:ℝ)| ≤ 2*(rate u^2)^2 := by rw [abs_zero]; positivity
  have hi := rise_bound u t
  obtain ⟨l,r⟩ := panel_exact hu z i t
  have e := l.compare hu b range lo ax
  have f := r.compare hu c range hi (Lock.Plate.axes_neg ax)
  refine ⟨e,f,fun gap => ?_⟩
  have s := comparison_spread range (incline_bound i t) lo hi ax gap
  exact ⟨s,lift_spread s e f⟩

end VertexDecision.Universal.Lattice


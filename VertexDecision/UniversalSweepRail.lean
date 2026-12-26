import VertexDecision.UniversalFabricAxis
import VertexDecision.TagAxis

noncomputable section
namespace VertexDecision.Universal.Fabric.Film
open Flare Trace Tilt
open Trace.Build (follow)
open Lock.Plate (StrictSide Trail)
open scoped Classical
set_option maxHeartbeats 680000
set_option maxRecDepth 4096
set_option Elab.async false

variable {p q : Pt} {e : step p q} {L : ℚ} {flip entry : Bool} {x y : V2}

def cycle (p q : Pt) (flip : Bool) (L : ℚ) := (rim p q flip L).map real2

def plot (e : step p q) (flip entry : Bool) (L : ℚ) (x : V2) :=
  nominal flip entry L (Function.invFun (shape e flip L) x)

theorem at_pt (e : step p q) (big : 40000 ≤ L) (flip entry : Bool) (i : Fin 10) :
    real2 (plot e flip entry L (shape e flip L i)) = Fabric.print flip entry L i := by
  rw [plot,Function.leftInverse_invFun (distinct e flip (by exact_mod_cast big)) i]
  rfl

def nearby (e : step p q) (flip : Bool) (L : ℚ) (v : V2) :=
  if ∃ s, v = shape e flip L (seat s) then factor L * 2 else clearance L

theorem limit (e : step p q) (flip : Bool) (big : 40000 ≤ L) (v : V2) :
    0 < nearby e flip L v ∧ nearby e flip L v ≤ clearance L := by
  have b : 40000 ≤ (L:ℝ) := by exact_mod_cast big
  have h := factor_pos b
  rw [nearby]
  split
  · refine ⟨by positivity,?_⟩
    apply mul_le_mul_of_nonneg_left _ h.le
    linarith
  exact ⟨(broad flip true big).1,le_rfl⟩

theorem endpoint (e : step p q) (flip : Bool) (big : 40000 ≤ L) (s : Seat) :
    nearby e flip L (real2 (pin p q flip L s)) = factor L * 2 := by
  rw [nearby,ite_eq_left]
  exact ⟨s,spot_real e flip big _⟩

theorem incident (e : step p q) (flip entry : Bool) (big : 40000 ≤ L) (i j : Fin 10)
    (a : j = i ∨ j = i+1) :
    |(Fabric.print flip entry L i).1-(Fabric.print flip entry L (i+1)).1| <
      nearby e flip L (shape e flip L j) := by
  rw [nearby]
  split
  · next h =>
      obtain ⟨s,k⟩ := h
      have b := distinct e flip (by exact_mod_cast big : 40000 ≤ (L:ℝ)) k
      exact socket_span flip entry big i s (a.imp (fun u => u.symm.trans b) (fun u => u.symm.trans b))
  exact span flip entry big i

def Valid (e : step p q) (flip entry : Bool) (L : ℚ) (x y : V2) :=
  |(real2 (plot e flip entry L x)).1 - (real2 (plot e flip entry L y)).1| <
    min (nearby e flip L x) (nearby e flip L y)

theorem next (e : step p q) (flip entry : Bool) (big : 40000 ≤ L) (i : Fin 10) :
    Valid e flip entry L (shape e flip L i) (shape e flip L (i+1)) := by
  rw [Valid,at_pt e big,at_pt e big]
  exact lt_min (incident e flip entry big _ _ (.inl rfl))
    (incident e flip entry big _ _ (.inr rfl))

theorem Valid.swap (h : Valid e flip entry L x y) : Valid e flip entry L y x := by
  rwa [Valid,abs_sub_comm,min_comm]

end VertexDecision.Universal.Fabric.Film

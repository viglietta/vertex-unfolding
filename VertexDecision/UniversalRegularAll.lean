import VertexDecision.UniversalRegularFork
import VertexDecision.UniversalBoughPlan

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Sheet Frame route)
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q} {x : XY}
set_option synthInstance.maxSize 16384

variable {L : ℚ}
set_option maxRecDepth 4096
open scoped Classical

theorem supplied (big : 40000 ≤ L) (preset : Sheet u h Q → Bool) (v : Distance.Block Q) :
    ∃ T, fitsAt (Bough.sense preset) L (cell h v) T := by
  apply frame big
  intro w k e f j
  exact Bough.compatible preset w e f k j

theorem pass (big : 40000 ≤ L) (preset : Sheet u h Q → Bool)
    (v : Frame u h Q) (a : Decor.connector v = false) :
    ∃ T, fitsAt (Bough.sense preset) L (.inl v) T := by
  rcases v with (g|e)|⟨s,_|_⟩|l
  · exact supplied big preset (.inl g)
  · contradiction
  · contradiction
  · exact supplied big preset (.inr s)
  contradiction

theorem same (preset : Sheet u h Q → Bool) {k : Sheet u h Q} {p : Lattice.Parts Q}
    (e : paired (.inr p) k x) : Bough.sense preset k = preset k := by
  rcases k with w|y
  · rcases e with e|e
    · rcases List.mem_append.mp e with a|a
      · rcases List.mem_append.mp a with b|b
        · obtain ⟨_,_,q⟩ := List.mem_map.mp b
          cases congrArg Pin.src q
        obtain ⟨_,_,q⟩ := List.mem_map.mp b
        cases congrArg Pin.dst q
      obtain ⟨_,_,q⟩ := List.mem_map.mp a
      cases congrArg Pin.src q
    rcases List.mem_append.mp e with a|a
    · rcases List.mem_append.mp a with b|b
      · obtain ⟨_,_,q⟩ := List.mem_map.mp b
        cases congrArg Pin.dst q
      obtain ⟨_,_,q⟩ := List.mem_map.mp b
      cases congrArg Pin.src q
    obtain ⟨l,_,q⟩ := List.mem_map.mp a
    have r : Wire.tail l = w := Sum.inl.inj (congrArg Pin.src q)
    subst w
    exact Bough.sense_tail _ _
  exact Bough.sense_device _ _

def Heads (L : ℚ) (preset : Sheet u h Q → Bool) :=
  ∀ p : Lattice.Parts Q, Decor.active (u:=u) (h:=h) (.inr p) = false →
    ∃ T, fitsAt preset L (.inr p) T

theorem all_passive (big : 40000 ≤ L) {preset : Sheet u h Q → Bool} (a : Heads L preset)
    (i : Sheet u h Q) (g : Decor.active i = false) :
    ∃ T, fitsAt (Bough.sense preset) L i T := by
  rcases i with j|p
  · exact pass big preset j g
  obtain ⟨T,v⟩ := a p g
  refine ⟨T,fun k x e z => ?_⟩
  rw [same preset e]
  exact v k x e z

end VertexDecision.Universal.Regular

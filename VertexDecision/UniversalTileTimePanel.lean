import VertexDecision.UniversalTileTimeTools
import VertexDecision.UniversalRegularNumber

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open scoped Classical

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q}

variable {L : ℚ} {x : XY}

theorem same (preset : Sheet u h Q → Bool) {k : Sheet u h Q} {p : Lattice.Parts Q}
    (e : Regular.paired (.inr p) k x) : sense preset k = preset k := by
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
    exact sense_tail _ _
  exact sense_device _ _

structure Stations (L : ℚ) (preset : Sheet u h Q → Bool) where
  rest : ∀ j : Lattice.Parts Q, Decor.active (u:=u) (h:=h) (.inr j) = false →
    Outline (route u h Q).board u (.inr j)
  fit : ∀ j e, Regular.fitsAt preset L (.inr j) (rest j e)

variable {a : Sheet u h Q → Bool}

def face (big : 40000 ≤ L) (s : Stations L a) (k : Sheet u h Q) (e : Decor.active k = false) :
    Outline (route u h Q).board u k := by
  rcases k with ((g|r)|⟨t,_|_⟩|l)|j
  · exact tile (sense a) big (.inl g)
  · contradiction
  · contradiction
  · exact tile (sense a) big (.inr t)
  · contradiction
  exact s.rest j e

theorem face_eq (big : 40000 ≤ L) (s : Stations L a) (v : Distance.Block Q)
    (e : Decor.active (cell h v) = false) : face big s _ e = tile (sense a) big v := by
  cases v <;> rfl

theorem face_fit (big : 40000 ≤ L) (s : Stations L a) (k : Sheet u h Q) (e : Decor.active k = false) :
    Regular.fitsAt (sense a) L k (face big s k e) := by
  rcases k with ((g|r)|⟨t,_|_⟩|l)|j
  · exact frame big (compatible a) (.inl g)
  · contradiction
  · contradiction
  · exact frame big (compatible a) (.inr t)
  · contradiction
  intro k x t z
  rw [same a t]
  exact s.fit _ e k x t z

def panel (big : 40000 ≤ L) (s : Stations L a) : Regular.Panel h Q L :=
  ⟨sense a,face big s,face_fit big s⟩

end VertexDecision.Universal.TileTime

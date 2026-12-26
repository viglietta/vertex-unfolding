import VertexDecision.UniversalDevicePreset
import VertexDecision.UniversalRegularNumber

noncomputable section
namespace VertexDecision.Universal.Device
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit LeadsOf Address Leads Parts Member)
open Wire (Sheet Frame route)
open Ten.World (Pose)
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {p : Address Q}
    {l : LeadsOf u h Q} {i : Fin 8} {z : Slot} {t : Build.Test} {L : ℚ} {x : XY}
open Regular (paired)
open VertexDecision.Universal.Lattice (StationPart blockAt)
variable {v : StationPart p} {k : Sheet u h Q}

variable {initial : Sheet u h Q → Bool}
set_option maxRecDepth 4096

def choose (large : 10^9 ≤ u) (big : 40000 ≤ L) (a : Bars L initial) (k : Sheet u h Q)
    (e : Decor.active k = false) : Fabric.Outline (route u h Q).board u k :=
  if g : ∃ j, k = .inr j ∧ supported j.1 then
    g.choose_spec.1.symm ▸ install h large big g.choose g.choose_spec.2
  else (Regular.all_passive big (heads large big a) k e).choose

theorem stable (large : 10^9 ≤ u) (big : 40000 ≤ L) (a : Bars L initial)
    (j : Lattice.Parts Q) (g : supported j.1)
    (e : Decor.active (u:=u) (h:=h) (.inr j) = false) :
    choose large big a (.inr j) e = install h large big j g := by
  have v : ∃ w, (.inr j : Sheet u h Q) = .inr w ∧ supported w.1 := ⟨j,rfl,g⟩
  rw [choose,dite_eq_left v]
  have same (b : Lattice.Parts Q) (q : (.inr j : Sheet u h Q) = .inr b) (f : supported b.1) :
      (q.symm ▸ install h large big b f : Fabric.Outline (route u h Q).board u (.inr j)) =
        install h large big j g := by
    obtain rfl := Sum.inr.inj q
    rfl
  exact same v.choose v.choose_spec.1 v.choose_spec.2

theorem ready (large : 10^9 ≤ u) (big : 40000 ≤ L) (a : Bars L initial) (k : Sheet u h Q)
    (e : Decor.active k = false) :
    Regular.fitsAt (Bough.sense (preset initial)) L k (choose large big a k e) := by
  by_cases g : ∃ j, k = .inr j ∧ supported j.1
  · obtain ⟨j,rfl,f⟩ := g
    rw [stable large big a j f e]
    exact mounted large big j f (assigned initial f)
  rw [choose,dite_eq_right g]
  exact (Regular.all_passive big (heads large big a) k e).choose_spec

def assemble (large : 10^9 ≤ u) (big : 40000 ≤ L) (a : Bars L initial) :
    Regular.Panel h Q L :=
  ⟨Bough.sense (preset initial),choose large big a,ready large big a⟩

theorem guards (large : 10^9 ≤ u) (big : 40000 ≤ L) (a : Bars L initial)
    (j : Lattice.Parts Q) (g : supported j.1)
    (e : Decor.active (u:=u) (h:=h) (.inr j) = false) :
    let A := assemble large big a
    Guards A.sense L (.inr j) (A.rest (.inr j) e) := by
  simp only [assemble,stable large big a j g]
  exact accepts large big j g (assigned initial g)

end VertexDecision.Universal.Device

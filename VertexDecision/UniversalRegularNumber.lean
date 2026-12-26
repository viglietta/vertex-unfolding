import VertexDecision.UniversalRegularAll
import VertexDecision.UniversalFabricSeat
import VertexDecision.UniversalSpliceSurface

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 240000

open Bloom.Search.Binary.Gen Complexity
open VertexDecision.Universal.Lattice.Time.SourceTable (pos grid scale)
open Printer (sourceOrder supply span ample PrintOrder)
open Decor (main select printed powered selected anchor)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

theorem unrank {F : Type} [Fintype F] [DecidableEq F] {D : Board F} (p : PrintOrder D)
    {i j : Fin p.data.n} {x : XY} (e : Wire.contact i j x ∈ p.data.D.pins) :
    Wire.contact (p.rank.symm i) (p.rank.symm j) x ∈ D.pins := by
  obtain ⟨⟨b,c,s,t⟩,h,g⟩ := List.mem_map.mp e
  change Pin.mk (p.rank b) (p.rank c) s t = Pin.mk i j x x at g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Pin.mk.inj g
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact p.pin_eq.mem_iff.mp h

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Sheet Frame route)
set_option synthInstance.maxSize 16384

structure Panel {n m : ℕ} {u : ℤ} (h : 0 < u) (Q : Fin m → Equation (Fin n)) (L : ℚ) where
  sense : Sheet u h Q → Bool
  rest : ∀ i : Sheet u h Q, Decor.active i = false → Fabric.Outline (route u h Q).board u i
  fit : ∀ i h, fitsAt sense L i (rest i h)

def assemble {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} (big : 40000 ≤ L) {preset : Sheet u h Q → Bool} (a : Heads L preset) :
    Panel h Q L where
  sense := Bough.sense preset
  rest i h := (all_passive big a i h).choose
  fit i h := (all_passive big a i h).choose_spec


namespace Panel
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {L : ℚ}
    (s : Panel h Q L) (p : PrintOrder (route u h Q).board)

def orient (i : Fin p.data.n) := s.sense (p.rank.symm i)

def other (i : Fin p.data.n) (a : Decor.rankedRole p Decor.active i = false) :
    Fabric.Outline p.data.D u i := Fabric.Outline.index p (s.rest _ a)

variable {f : Decor.Weld p.data.D → Bool} (a : Decor.Sound p.data.D)
    (big : 40000 ≤ L)
    (mode : ∀ w, Decor.rankedRole p Decor.active (main f w false) = true ∧
      Decor.rankedRole p Decor.active (main f w true) = false)

theorem holds : ((Fabric.connectors h Q).index p).Holds h big (s.orient p) (s.other p) a
    (flip:=f) (fun w => (mode w).1) (Stock.shown L 0 (.inl true)) := by
  intro w
  dsimp only
  have e := welded a f w
  have k : paired (p.rank.symm (main f w true)) (p.rank.symm (main f w false)) (anchor a w) :=
    e.imp (unrank p) (unrank p)
  have eq : ((Fabric.connectors h Q).index p).sheet h big (s.orient p) (s.other p)
      (main f w true) = s.other p _ (mode w).2 := by
    simp only [Fabric.Links.sheet,dite_eq_right (Bool.eq_false_iff.mp (mode w).2)]
  rw [eq]
  exact s.fit _ (mode w).2 _ _ k (mode w).1

variable (t : p.data.D.graph.Tree) (c : Exclusive.Clear p.data.D.pins)

def rims (f : Decor.Weld p.data.D → Bool)
    (mode : ∀ w, Decor.rankedRole p Decor.active (main f w false) = true ∧
      Decor.rankedRole p Decor.active (main f w true) = false) :=
  ((Fabric.connectors h Q).index p).rims h big (s.orient p) (s.other p) a t c f
    (fun w => (mode w).1)

def seat : Decor.Seating (s.rims p a big t c f mode) a L :=
  ((Fabric.connectors h Q).index p).seating h big (s.orient p) (s.other p) a t c
    (flip:=f) (fun w => (mode w).1) (s.holds p a big mode)

theorem width (i : Fin p.data.n) : ((s.rims p a big t c f mode).rim i).length ≤ 10 :=
  (((Fabric.connectors h Q).index p).sheet h big (s.orient p) (s.other p) i).bound

end Panel

end VertexDecision.Universal.Regular

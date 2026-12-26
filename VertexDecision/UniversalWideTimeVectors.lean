import VertexDecision.UniversalWideTimeChecks

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Outline Cap.Pins Flare DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
    {A : Pins U K R} {sel : Nonroot A.strip.root → Fin 3}


open Alg

def planeShift (z : Alg.Frame) (x y t : Alg.Q) : Alg.T :=
  (x,y,t+(Alg.grad z.p).1*x+(Alg.grad z.p).2*y)

theorem shift_real {z : Alg.Frame} {c : DiskSection.Chart} (a : z.Matches c)
    (x y t : Alg.Q) :
    Alg.embed (output (planeShift z x y t)) = vector c x.real y.real t.real := by
  simp only [embed_out,planeShift,real,Q.add,Q.mul,a.plane.1,a.plane.2,vector]

def document (z : Alg.Frame) (g : Fin 3) (j : Fin 4) (t : ℚ) : WideTime.Patch :=
  let a := Q.read t * Q.read z.m / Q.read 3000
  let zero := Q.read 0
  ⟨g,fun i => z.p (z.order i),tip z g j t,
    output (planeShift z zero (Q.read t*z.bias j) (Q.read t)),
    output (planeShift z (z.hand*a) (z.slope*a) zero),
    output (planeShift z zero (z.offset*a) zero),
    output (planeShift z zero (z.offset*a*z.h) zero)⟩

theorem printCheck {z : Alg.Frame} {c : DiskSection.Chart} (a : z.Matches c)
    (g : Fin 3) (j : Fin 4) (t : ℚ) (i : ShortBand.Pt) :
    Alg.embed (patchPoint (document z g j t) i) =
      (profile c z.q j g).pos t (Alg.embed (tip z g j t)) i := by
  rcases i with k|(_|k)
  · exact (congrFun a.exact k).symm
  · rfl
  rw [patchPoint,band_eq]
  change _ = (c.vary (c.trial z.q j)).point t (ShortBand.keep g k)
  rw [point_eq]
  rw [show (c.vary (c.trial z.q j)).anchor = z.rim ∘ z.order from a.exact]
  simp only [document,shift_real a,Q.mul,Q.div,Q.reading,a.sign,a.scale,
    a.ratio,a.offset,a.slope,a.bias,Chart.vary,ShortBand.node,Rat.cast_zero,Rat.cast_ofNat]
  rfl

end

end VertexDecision.Universal.WideTime

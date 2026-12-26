import VertexDecision.DiskShortPlate
import VertexDecision.UniversalWideTimePolytope

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)
open Decor (Weld Sound)
open Decor.Time (BaseData Job Request)
open Printer
open VertexDecision.Universal.Lattice.Time.SourceTable (scale pos scaleT)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false



open DiskSection
open VertexMachine.Board (Small)
variable {A B : Type} {w : A → Word} {v : B → Word}

structure Patch where
  choice : Fin 3
  root : Fin 3 → Alg.P
  tip : Alg.P
  shift : Alg.P
  hor : Alg.P
  vert : Alg.P
  rise : Alg.P

def band (p : Patch) (i : ShortBand.Index) : Alg.P :=
  let n := ShortBand.node p.choice i
  p.root n.origin + p.shift + (n.x : ℚ) • p.hor + (n.y : ℚ) • p.vert + (n.rise : ℚ) • p.rise

def patchPoint (p : Patch) : ShortBand.Pt → Alg.P
  | .inl i => p.root i
  | .inr none => p.tip
  | .inr (some i) => band p i

theorem rational (x : Flare.V3) (h : Over rationals x) : ∃ p : Alg.P, Alg.embed p = x := by
  obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp h.1
  obtain ⟨b,hb⟩ := RingHom.mem_fieldRange.mp h.2.1
  obtain ⟨c,hc⟩ := RingHom.mem_fieldRange.mp h.2.2
  exact ⟨(a,b,c),Prod.ext ha (Prod.ext hb hc)⟩

def vector (c : DiskSection.Chart) (x y z : ℝ) : Flare.V3 := (x,y,z + c.g.1*x + c.g.2*y)

theorem vectorQ {c : DiskSection.Chart} (h : c.Defined rationals)
    {x y z : ℝ} (a : x ∈ rationals) (b : y ∈ rationals) (d : z ∈ rationals) :
    ∃ p : Alg.P, Alg.embed p = vector c x y z :=
  rational _ ⟨a,b,rationals.add_mem (rationals.add_mem d
    (rationals.mul_mem h.plane.1 a)) (rationals.mul_mem h.plane.2 b)⟩

theorem band_eq (p : Patch) (i : ShortBand.Index) :
    let n := ShortBand.node p.choice i
    Alg.embed (band p i) = Alg.embed (p.root n.origin) + Alg.embed p.shift +
      (n.x : ℝ) • Alg.embed p.hor + (n.y : ℝ) • Alg.embed p.vert + (n.rise : ℝ) • Alg.embed p.rise := by
  simp [band,Alg.embed]

theorem point_eq (c : DiskSection.Chart) (t : ℝ) (i : DiskSection.Index) :
    let a := t * c.M / 3000
    let n := DiskSection.node i
    c.point t i = c.anchor n.origin + vector c 0 (t*c.drift) t +
      (n.x : ℝ) • vector c (c.sign*a) (c.slope*a) 0 +
      (n.y : ℝ) • vector c 0 (c.μ*a) 0 +
      (n.rise : ℝ) • vector c 0 (c.μ*a*c.h) 0 := by
  simp [Chart.point,Chart.foot_eq,Chart.rate,Chart.vx,Chart.vy,DiskArms.velocity,vector,Prod.ext_iff]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem chartPatch {c : DiskSection.Chart} {t : ℝ} {W : Flare.V3}
    (h : c.Defined rationals) (e : t ∈ rationals) (u : Over rationals W) (g : Fin 3) :
    ∃ p : Patch, p.choice = g ∧ ∀ i, Alg.embed (patchPoint p i) =
      (ShortBand.Profile.mk c g).pos t W i := by
  obtain ⟨w,hw⟩ := rational W u
  choose r hr using fun i => rational _ (h.feet i)
  have a := rationals.div_mem (rationals.mul_mem e h.scale)
    (show (3000 : ℝ) ∈ rationals by exact_mod_cast natCast_mem rationals 3000)
  have b := rationals.mul_mem h.offset a
  obtain ⟨d,hd⟩ := vectorQ h rationals.zero_mem (rationals.mul_mem e h.bias) e
  obtain ⟨x,hx⟩ := vectorQ h (rationals.mul_mem h.sign a) (rationals.mul_mem h.slope a) rationals.zero_mem
  obtain ⟨y,hy⟩ := vectorQ h rationals.zero_mem b rationals.zero_mem
  obtain ⟨z,hz⟩ := vectorQ h rationals.zero_mem (rationals.mul_mem b h.ratio) rationals.zero_mem
  refine ⟨⟨g,r,w,d,x,y,z⟩,rfl,?_⟩
  rintro (i|(_|i))
  · exact hr i
  · exact hw
  rw [patchPoint,band_eq]
  simp only [hr,hd,hx,hy,hz]
  exact (point_eq c t (ShortBand.keep g i)).symm


end VertexDecision.Universal.WideTime

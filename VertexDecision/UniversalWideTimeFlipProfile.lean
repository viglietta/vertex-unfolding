import VertexDecision.UniversalWideTimeFlipTable
import VertexDecision.UniversalWideInteger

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



open VertexMachine.Param (Names named Maps PinsTime)
open VertexMachine.Board (Given)
variable {A B : Type} {w : A → Word} {v : B → Word} {s : A → Folio}

open Cap.Pins

variable {s : Folio} {C : s.kit.Flag → P2} {w : s.req.job.Post → ℝ}
    {P : s.kit.pins.Ancestry}

theorem scaledMirror (b : Reversal s) (fit : s.kit.Scaled (real2 ∘ C)) :
    s.kit.Scaled (real2 ∘ (pins s).reprint b C) := by
  intro u x y
  exact ((pins s).reprint_sq b C (x:=⟨u,x⟩) (y:=⟨u,y⟩) rfl).trans (fit u x y)

theorem orientedProfile (b : Reversal s) (a : Prototype P C w) :
    ∃ Q : (flipped b).Ancestry, Prototype Q ((pins s).reprint b C) w := by
  obtain ⟨D,h⟩ := s.kit.pins.changeRoot a (s.kit.turn (first s)) (free s).2
  exact ((pins s).reorient b).changeRoot ((pins s).reprint_prototype b h)
    (adjusted b) (freeFront b).2

def visible (b : Reversal s) (task : Prop) :=
  task → ∃ f, s.kit.Placed f ∧ s.kit.Exposed (adjusted b) f

theorem reverseChoice (b : Reversal s) (fit : s.kit.Scaled (real2 ∘ C)) (a : Prototype P C w)
    (size : ∀ i, (s.kit.list i).length ≤ 18)
    {task : Prop} (yes : visible b task) (back : ∀ f, s.kit.Placed f → task) :
    ∃ c : Projection s, c.planar = C ∧ reversedValid b c task := by
  let R := (pins s).reprint b C
  obtain ⟨Q,t⟩ := orientedProfile (P:=P) b a
  obtain ⟨d,f,e⟩ := rationalWidth t
  have small : ∀ v ∈ Finset.univ.image d, ScalarQ v := by
    intro v m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact e i
  obtain ⟨n,q,B,cfg⟩ := Catalog.prepare (Finset.univ.image R) (Finset.univ.image d) small
  have mem (i) : R i ∈ Finset.univ.image R := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have inc (i) : d i ∈ Finset.univ.image d := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨F,y,j,k⟩ := cfg.drawing f mem inc
  refine ⟨⟨C,spun R q,F,n⟩,rfl,d,fun i => (s.kit.sides i).trans (size i),
    fun i => cfg.before _ (mem i),fun i => cfg.after _ (mem i),
    fun i => cfg.width _ (inc i),y,j,fun u => (flipped b).spin_width R d q u (f.width u).2,k,?_,?_⟩
  · rintro ⟨g,ha⟩
    obtain ⟨p,h⟩ := (s.kit.print_iff (scaledMirror b fit)).mp ⟨g,ha.rigid,ha.apart,ha.pin⟩
    exact back p h
  intro k
  obtain ⟨p,h,z⟩ := yes k
  obtain ⟨g,u,r⟩ := s.kit.western (scaledMirror b fit) (adjusted b) (freeFront b).2 p h z
  exact ⟨g,⟨u.rigid,u.apart,u.pin⟩,r⟩

theorem anyReverse (s : Folio) (b : Reversal s)
    (a : ∃ (P : s.kit.pins.Ancestry) (C : s.kit.Flag → P2) (w : s.req.job.Post → ℝ),
      s.kit.Scaled (real2 ∘ C) ∧ Prototype P C w) (size : ∀ i, (s.kit.list i).length ≤ 18)
    {task : Prop} (yes : visible b task) (back : ∀ f, s.kit.Placed f → task) :
    ∃ c : Projection s, reversedValid b c task := by
  obtain ⟨P,C,w,fit,h⟩ := a
  obtain ⟨c,_,ok⟩ := reverseChoice (P:=P) (w:=w) (C:=C) b fit h size yes back
  exact ⟨c,ok⟩

theorem wideReverse (x : Word) (b : Reversal (source true x))
    (yes : visible b (problem x)) :
    ∃ c : Projection (source true x), reversedValid b c (problem x) :=
  anyReverse (source true x) b (Wide.prototype x) (size true x) yes (extract true x)


end VertexDecision.Universal.WideTime

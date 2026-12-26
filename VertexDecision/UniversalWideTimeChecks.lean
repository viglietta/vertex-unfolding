import VertexDecision.DiskShortPlate
import VertexDecision.UniversalWideTimeCascade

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
def testPanel (z : Alg.Frame) (g : Fin 3) (j : Fin 4) (k : Fin 29)
    (t T : ℚ) (i : ShortBand.Index) : Alg.Q :=
  let p := z.panel j (ShortBand.keep g i) t
  let q := z.panel j (ShortBand.keep g (ShortBand.next i)) t
  Alg.orient p q (z.top j k T) + Alg.orient p q (z.origin (ShortBand.keep g i))/Alg.Q.read t *
    (Alg.Q.read T-Alg.Q.read t)

def offsetClear (z : Alg.Frame) (g : Fin 3) (j : Fin 4) (t T : ℚ) (k : Fin 29) :=
  (List.finRange 22).all fun i => (testPanel z g j k t T i).nz

def trial (z : Alg.Frame) (g : Fin 3) (j : Fin 4) (t T : ℚ) :=
  Alg.first (offsetClear z g j t T)

def profile (c : DiskSection.Chart) (q : ℚ) (j : Fin 4) (g : Fin 3) : ShortBand.Profile :=
  ⟨c.vary (c.trial q j),g⟩

theorem panelCheck {z : Alg.Frame} {c : DiskSection.Chart} (a : z.Matches c)
    (g : Fin 3) (j : Fin 4) (k : Fin 29) (t T : ℚ) (i : ShortBand.Index) :
    let d := profile c z.q j g
    (testPanel z g j k t T i).real = (d.panelPlane t i).atPt (d.C.candidate z.q T k) := by
  let d := profile c z.q j g
  have e : Alg.real (z.origin (ShortBand.keep g i)) = d.foot i := a.origin _
  simp only [testPanel,Q.add,Q.sub,Q.div,Q.mul,Q.reading,orient_real,a.panel,a.top,e,d,
    ShortBand.Profile.panelPlane,Chart.tiltForm,Chart.combine_eval,Chart.candidate_level,
    sub_zero,Chart.through_eval,Plane.det,Chart.project,Separation.orient,
    Prod.fst_sub,Prod.snd_sub,profile,ShortBand.Profile.point,ShortBand.Profile.idx,ShortBand.Profile.foot,Chart.level_foot]
  ring

theorem offsetClear_iff {z : Alg.Frame} {c : DiskSection.Chart} (a : z.Matches c)
    (g : Fin 3) (j : Fin 4) (k : Fin 29) (t T : ℚ) :
    let d := profile c z.q j g
    offsetClear z g j t T k = true ↔ d.Avoids t (d.C.candidate z.q T k) := by
  simp only [offsetClear,List.all_eq_true,List.mem_finRange,true_implies,Q.nz_iff,panelCheck a,
    ShortBand.Profile.Avoids]

def topLevel (z : Alg.Frame) (t : ℚ) : ℚ := 1000*z.m*t

def tip (z : Alg.Frame) (g : Fin 3) (j : Fin 4) (t : ℚ) : Alg.P :=
  Alg.output (z.top j (trial z g j t (topLevel z t)) (topLevel z t))

theorem chosenTip {z : Alg.Frame} {c : DiskSection.Chart} (a : z.Matches c)
    (g : Fin 3) (j : Fin 4) {t : ℚ} (tp : 0 < (t:ℝ))
    (valid : (profile c z.q j g).C.Valid z.q)
    (near : (profile c z.q j g).Close t) :
    let d := profile c z.q j g
    d.Works t (Alg.embed (tip z g j t)) ∧
      ∃ k : Fin 29, Alg.embed (tip z g j t) = d.C.candidate z.q (1000*(z.m:ℝ)*t) k := by
  intro d
  let T := topLevel z t
  have eq : (T:ℝ) = 1000*(z.m:ℝ)*t := by simp [T,topLevel]
  have high : (t:ℝ) < T := by
    rw [eq,← a.scale]
    linarith only [mul_le_mul_of_nonneg_right c.big tp.le,tp]
  obtain ⟨l,_,n,_,_⟩ := d.tips valid tp high
  let k := trial z g j t T
  have b := (offsetClear_iff a g j k t T).mp (hit _ ⟨l,(offsetClear_iff a g j l t T).mpr n⟩)
  have e : Alg.embed (tip z g j t) = d.C.candidate z.q T k := a.top j k T
  rw [e]
  have h : (t:ℝ) < d.level.atPt (d.C.candidate z.q T k) := by
    simpa only [ShortBand.Profile.level,Chart.candidate_level] using high
  have tall : Branches.Tall d.C.O (d.C.candidate z.q T k) (1000*d.C.M*t) := by
    have hh : d.C.M = z.m := a.scale
    rw [hh,← eq]
    exact valid.tall (tp.trans high) k
  exact ⟨⟨h,b,d.proper tp h,d.planar tp h,d.lateral_seam tp,d.crown_seam tp h,
    d.ledge_seam tp b,near.walk valid tp tall⟩,k,by rw [eq]⟩

end

end VertexDecision.Universal.WideTime

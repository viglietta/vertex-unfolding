import VertexDecision.UniversalBoughRail
import VertexDecision.UniversalFabricRoof

noncomputable section
namespace VertexDecision.Universal.Bough
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Site)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v w : Distance.Block Q} {e : Rail u h Q} {p q : Pt}

open Regular (socket other adjacent)
open Fabric (view hand shaft across)
open Fabric.Tines (Faces ray transform)

def vacant (h : 0 < u) (v : Distance.Block Q) := (gap h v).choose

def stem (h : 0 < u) (v : Distance.Block Q) := Block.cell v + Block.cell v - vacant h v

theorem leg (h : 0 < u) (v : Distance.Block Q) : step (Block.cell v) (stem h v) := by
  have r : step (Block.cell v) (vacant h v) := (gap h v).choose_spec.1
  simp only [step,stem,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at r ⊢
  omega

def pose (h : 0 < u) (v : Distance.Block Q) := view (leg h v) false false

theorem axes {x : Pt} (e : step p q) (s : step p x) (a : x ≠ p+p-q) :
    ∃ j, realPt (x-p) = ray (view e false false) j := by
  have i := Trunk.near_iff.mpr e
  have k := Trunk.near_iff.mpr s
  simp only [Trunk.neighbors,List.mem_cons,List.not_mem_nil,or_false] at i k
  rcases i with rfl|rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl|rfl
  all_goals first
    | (exfalso; apply a; ext <;> simp <;> omega)
    | (refine ⟨none,?_⟩; simp [ray,view,hand,shaft]; done)
    | (refine ⟨some false,?_⟩; ext <;> simp [ray,view,hand,across,realPt,Trunk.transverse]; done)
    | (refine ⟨some true,?_⟩; ext <;> simp [ray,view,hand,across,realPt,Trunk.transverse])

theorem faces (h : 0 < u) (v : Distance.Block Q) :
    Faces (pose h v) (Block.cell v) (Block.dirs u h v) := by
  intro x s a
  apply axes (leg h v) s
  rw [stem,sub_sub_cancel]
  intro k
  exact (gap h v).choose_spec.2 (k ▸ a : Block.dirs u h v (vacant h v))

def Accept (v : Distance.Block Q) (e : Rail u h Q) (far flip : Bool) :=
  ∃ j, realPt (other e far - Block.cell v) = ray (pose h v) j ∧
    view (Rail.adj e) flip far = transform (pose h v) j

theorem orient {far : Bool} (s : Block.cell v = socket e far) : ∃ flip, Accept v e far flip := by
  obtain ⟨a,b⟩ := used s
  obtain ⟨j,r⟩ := faces h v _ a b
  have o : (transform (pose h v) j).org = 0 := by cases j <;> rfl
  have k : (transform (pose h v) j).v = -ray (pose h v) j := by
    rcases j with _|(_|_) <;> simp [transform,Fabric.Tines.frame,ray,hand]
  have y : (transform (pose h v) j).v = hand (!far) (shaft (Rail.start e) (Rail.stop e)) := by
    rw [k,← r,s]
    cases far <;> ext <;> simp [Regular.socket,other,hand,shaft,realPt]
  obtain ⟨flip,z⟩ := Fabric.Tines.sense (Rail.adj e) far _ o y
  exact ⟨flip,j,r,z⟩

end VertexDecision.Universal.Bough


import VertexDecision.UniversalDeviceSlots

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

theorem Cover.mark {T : Pose} {v : V2} {r : ℝ} {A : Set V2} (a : Cover r T v A) :
    v ∈ A := by
  have q := a.roof.atPin
  simpa [embed,Lock.place] using q

structure Kit (h : 0 < u) (L : ℚ) (p : Address Q) where
  data : StationPart p → Raw u
  passive : ∀ v, Decor.active (pass h p v) = false
  stock : ∀ v, ∀ x ∈ (blockAt u h p).data.corners v,
    read u x ∈ convexHull ℝ (Lock.Plate.corners (data v).rim)
  pins : ∀ q ∈ (blockAt u h p).data.pins,
    read u q.left ∈ Lock.Plate.corners (data q.src).rim ∧
    read u q.right ∈ Lock.Plate.corners (data q.dst).rim
  accepts : ∀ j : Leads u h p, let l := (⟨p,j⟩ : LeadsOf u h Q)
    Cover L (axes l (want p)) (read u ((route u h Q).site l))
      (Lock.Plate.corners (data (terminal h p j)).rim)

def Kit.install (C : Kit h L p) (v : StationPart p) :
    Fabric.Outline (route u h Q).board u (pass h p v) where
  rim := (C.data v).centered
  origin := (C.data v).origin
  rich := (C.data v).circle
  zero := (C.data v).zero
  bound := (C.data v).bound
  core x g := (C.data v).core (C.stock v x g)
  prior x g := by
    apply (C.data v).prior
    rcases selected g with ⟨j,rfl,rfl⟩|⟨q,a,e|e⟩
    · exact (C.accepts j).mark
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact (C.pins _ a).1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (C.pins _ a).2

def Guards (sense : Sheet u h Q → Bool) (L : ℚ) (i : Sheet u h Q)
    (T : Fabric.Outline (route u h Q).board u i) :=
  ∀ k x, paired i k x → ∀ z : Decor.active k = true,
    Cover L (((Fabric.connectors h Q).part k z).axes (sense k) x)
      (atCorner T.origin (unit u)⁻¹ x) (Lock.Plate.corners T.rim)

theorem Kit.guards (C : Kit h L p) {sense : Sheet u h Q → Bool}
    (s : Good sense p) (v : StationPart p) :
    Guards sense L (pass h p v) (C.install v) := by
  intro k x g a
  rcases passive_pair g with ⟨j,rfl,rfl,rfl⟩|⟨w,rfl⟩
  · rw [setting,s j]
    exact (C.data _).stamp (C.accepts j)
  exact (Bool.false_ne_true ((C.passive w).symm.trans a)).elim

theorem Guards.fits {sense : Sheet u h Q → Bool} {T : Fabric.Outline (route u h Q).board u k}
    (g : Guards sense L k T) : Regular.fitsAt sense L k T :=
  fun i x b a => (g i x b a).contains

theorem Kit.fits (C : Kit h L p) {sense : Sheet u h Q → Bool}
    (s : Good sense p) (v : StationPart p) :
    Regular.fitsAt sense L (pass h p v) (C.install v) := (C.guards s v).fits

end VertexDecision.Universal.Device

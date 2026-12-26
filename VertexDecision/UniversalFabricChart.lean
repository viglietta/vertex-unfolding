import VertexDecision.UniversalFabricLink

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} {C : R → V2} {k : ℝ}
    {T : Pose} {o : V2} {a : ℝ} {P : Plate A C k}

def undo (T : Pose) (o : V2) (a : ℝ) (z : V2) := T.dual (a⁻¹ • (z-o))

theorem restore (ha : 0 < a) (z : V2) : embed T o a (undo T o a z) = z := by
  rw [embed,undo,T.dual_place,smul_inv_smul₀ ha.ne',add_sub_cancel]

theorem unique (ha : 0 < a) : Function.Injective (embed T o a) := by
  intro x y eq
  have e := scaled T o a x y
  rw [eq,sub_self,show sq2 (0:V2) = 0 by simp [sq2,dot2]] at e
  have g := (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ ha.ne')
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at g
  ext <;> nlinarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]

theorem unpack (ha : 0 < a) (z : V2) : undo T o a (embed T o a z) = z :=
  unique (T:=T) (o:=o) ha (restore ha _)

theorem area (T : Pose) (o : V2) (a : ℝ) (x y z : V2) :
    Lock.det (embed T o a x-embed T o a z) (embed T o a y-embed T o a z) =
      a^2 * Lock.det T.u T.v * Lock.det (x-z) (y-z) := by
  simp [embed,Lock.place,Lock.det]
  ring

theorem spanning (P : Plate A C k) (T : Pose) (o : V2) (ha : 0 < a) :
    ∃ x, embed T o a x ∈ P.corners ∧
    ∃ y, embed T o a y ∈ P.corners ∧ Lock.det x y ≠ 0 := by
  obtain ⟨x,hx,y,hy,d⟩ := P.axis
  by_contra! s
  have vanish (u v : V2) (hu : u ∈ P.corners) (hv : v ∈ P.corners) :
      Lock.det (undo T o a u) (undo T o a v) = 0 :=
    s _ (by rw [restore ha]; exact hu) _ (by rw [restore ha]; exact hv)
  have h := area T o a (undo T o a x) (undo T o a y) (undo T o a 0)
  rw [restore ha,restore ha,restore ha,sub_zero,sub_zero] at h
  apply d
  rw [h]
  suffices Lock.det (undo T o a x-undo T o a 0) (undo T o a y-undo T o a 0) = 0 by
    rw [this,mul_zero]
  have r := vanish x y hx hy
  have u := vanish x 0 hx P.origin
  have v := vanish 0 y P.origin hy
  simp only [Lock.det,Prod.fst_sub,Prod.snd_sub] at r u v ⊢
  linear_combination r-u-v

def recenter (P : Plate A C k) (T : Pose) (ho : o ∈ P.corners) (ha : 0 < a) :
    Plate A C (k / a) where
  id := P.id
  corners := {z | embed T o a z ∈ P.corners}
  loc := P.loc ∘ embed T o a
  owner := fun z h => P.owner _ h
  origin := by simpa [embed,Lock.place] using ho
  axis := spanning P T o ha
  metric := by
    intro x hx y hy
    have h := P.metric _ hx _ hy
    rw [scaled] at h
    simp only [Function.comp_apply,div_pow]
    field_simp
    exact h

theorem chart (P : Plate A C k) (T : Pose) (ho : o ∈ P.corners) (ha : 0 < a) :
    Chart P (recenter P T ho ha) T o a :=
  ⟨ha,by field_simp,fun _ h => ⟨h,rfl⟩⟩

theorem recentered_face (P : Plate A C k) (T : Pose) (ho : o ∈ P.corners)
    (ha : 0 < a) (x : V2) :
    x ∈ (recenter P T ho ha).face ↔ embed T o a x ∈ P.face := by
  constructor
  · exact fun h => convexHull_min
      (show (recenter P T ho ha).corners ⊆ {z | embed T o a z ∈ P.face} from
       fun _ w => subset_convexHull ℝ _ w)
      (pull (convex_convexHull _ _) T o a) h
  have cv : Convex ℝ {z | undo T o a z ∈ (recenter P T ho ha).face} := by
    intro u hu v hv b c hb hc s
    have lin : undo T o a (b • u + c • v) = b • undo T o a u + c • undo T o a v := by
      rw [show c = 1-b by linarith]
      ext <;> simp [undo,Pose.dual,dot2] <;> ring
    change undo T o a _ ∈ (recenter P T ho ha).face
    rw [lin]
    exact convex_convexHull ℝ (recenter P T ho ha).corners hu hv hb hc s
  have step : P.corners ⊆ {z | undo T o a z ∈ (recenter P T ho ha).face} := by
    intro z hz
    apply subset_convexHull ℝ (recenter P T ho ha).corners
    change embed _ _ _ _ ∈ P.corners
    rw [restore ha]
    exact hz
  intro hx
  have b : undo T o a (embed T o a x) ∈ (recenter P T ho ha).face :=
    convexHull_min step cv hx
  rwa [unpack ha] at b

theorem bond {Q : Plate A C k} {w : V2} (T : Pose) (ho : o ∈ P.corners)
    (hw : w ∈ Q.corners) (ha : 0 < a) : (recenter P T ho ha).Bond (recenter Q T hw ha) 0 ↔
      Tie P Q o w := by
  simp [Plate.Bond,recenter,Tie,embed,Lock.place,ho,hw]

end VertexDecision.Universal.Fabric


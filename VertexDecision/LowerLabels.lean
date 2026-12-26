import VertexDecision.WallSize

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Patch
open scoped Classical
variable {V T P U B : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable [Fintype P] [Fintype T] (order : Ordinary P sel → Bool)
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))

theorem uses_wall (w : Option P) (x : Vertex V P sel) :
    L.coreUses special sel order C count (.inr (wallIndex special sel w)) (.inl x) ↔
      L.top special sel w (.inl x) := by
  unfold coreUses shellUses
  rw [show (shellEquiv special sel).symm (Sum.inl (.inr (wallIndex special sel w))) =
    (Sum.inr (Sum.inr w) : SurfaceF U P sel) from wallIndex_inv special sel w]
  rfl

theorem uses_ground (w : Option P) (x : B) :
    L.coreUses special sel order C count (.inr (wallIndex special sel w)) (.inr x) ↔
      Walls.feet L.perm C.floor w x := by
  unfold coreUses shellUses
  rw [show (shellEquiv special sel).symm (Sum.inl (.inr (wallIndex special sel w))) =
    (Sum.inr (Sum.inr w) : SurfaceF U P sel) from wallIndex_inv special sel w]
  rfl

theorem lower_plate (x : B → V3) (y : Vertex V P sel → V3) (u : U) :
    L.coreFace special sel order C count (Sum.elim y x) (.inl u) = FaceOn x C.plate u := by
  funext z
  apply propext
  constructor
  · rintro ⟨b|b,a,rfl⟩
    · exact False.elim a
    exact ⟨b,a,rfl⟩
  · rintro ⟨b,a,rfl⟩
    exact ⟨.inr b,a,rfl⟩

theorem lower_wall (x : B → V3) (y : Vertex V P sel → V3) (w : Option P) (z : V3) :
    L.coreFace special sel order C count (Sum.elim y x) (.inr (wallIndex special sel w)) z ↔
      z = x (C.floor w) ∨ z = x (C.floor (L.succ w)) ∨
      z = y (corner (L.foot w)) ∨ z = y (corner (L.foot (L.succ w))) ∨
      ∃ b p, ∃ i : Bool, host special b p = w ∧ z = y (corner (Cap.S b p (if i then 2 else 0))) := by
  constructor
  · rintro ⟨a|a,h,rfl⟩
    · rw [L.uses_wall] at h
      rcases h with e|e|⟨b,p,k,eq,ne,e⟩
      · obtain rfl := Sum.inl.inj e
        exact .inr (.inr (.inl rfl))
      · obtain rfl := Sum.inl.inj e
        exact .inr (.inr (.inr (.inl rfl)))
      obtain rfl := Sum.inl.inj e
      refine .inr (.inr (.inr (.inr ?_)))
      rcases (by omega : k = 0 ∨ k = 2) with rfl|rfl
      · exact ⟨b,p,false,eq,rfl⟩
      · exact ⟨b,p,true,eq,rfl⟩
    · rw [L.uses_ground] at h
      rcases h with rfl|rfl
      · exact .inl rfl
      exact .inr (.inl rfl)
  · rintro (rfl|rfl|rfl|rfl|⟨b,p,i,s,rfl⟩)
    · exact ⟨.inr _,(L.uses_ground special sel order C count w _).mpr (.inl rfl),rfl⟩
    · exact ⟨.inr _,(L.uses_ground special sel order C count w _).mpr (.inr rfl),rfl⟩
    · exact ⟨.inl _,(L.uses_wall special sel order C count w _).mpr (.inl rfl),rfl⟩
    · exact ⟨.inl _,(L.uses_wall special sel order C count w _).mpr (.inr (.inl rfl)),rfl⟩
    exact ⟨.inl _,(L.uses_wall special sel order C count w _).mpr
      (.inr (.inr ⟨b,p,if i then 2 else 0,s,by cases i <;> decide,rfl⟩)),rfl⟩

end VertexDecision.Cap.Outline

namespace VertexDecision.Cap.Pins.Parameters
open Flare Patch Plane Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}

set_option synthInstance.maxSize 16384

variable {v : Apex A} {T : A.Tile} {sel : Nonroot T → Fin 3}
variable {order : Ordinary A.WallIndex sel → Bool} {C : Cladding A.WallIndex sel}
variable [Fintype K] [Fintype U]

def joined (order : Ordinary A.WallIndex sel → Bool) (x : A.Bottom → V3) (v : Apex A)
    (C : Cladding A.WallIndex sel) :=
  A.plan.coreFace A.plates.special sel order A.foundation A.tile_count (assign x v C)

theorem plate (u : U) :
    joined order (pos d) v C (.inl u) = A.baseFace (pos d) u :=
  A.plan.lower_plate _ _ _ _ _ _ _ _

def faceWall (order : Ordinary A.WallIndex sel → Bool) (x : A.Bottom → V3) (v : Apex A)
    (C : Cladding A.WallIndex sel) (j : Option A.WallIndex) :=
  joined order x v C (.inr (wallIndex A.plates.special sel j))

def floorPoint (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (d : ℝ) (j k : Option A.WallIndex) :=
  (D.frame X pos d j).chart (A.planFoot (X d) k) (A.planZ (pos d) k)

theorem Attached.actual (m : D.Attached X pos δ h r d v)
    (j : Option A.WallIndex) (x : V3) :
    faceWall order (pos d) v C j x ↔
      x = pos d (A.foundation.floor j) ∨ x = pos d (A.foundation.floor (A.plan.succ j)) ∨
      x = realize (δ d) D.H (D.low X pos d (A.plates.mark j)) ∨
      x = realize (δ d) D.H (D.low X pos d (A.plates.march (A.plates.mark j))) ∨
      ∃ b p i, host A.plates.special b p = j ∧ x = D.post X pos δ h r d j b i := by
  unfold faceWall joined assign
  rw [A.plan.lower_wall]
  have eq : ∀ w, topPos v C (corner (A.plan.foot w)) =
      realize (δ d) D.H (D.low X pos d (A.plates.mark w)) := by
    intro w
    rw [on_corner]
    unfold foot Outline.low
    rw [m.low,A.plan_start]
  rw [eq,eq,A.ordered,A.plates.marked]
  simp only [on_corner,m.post]
  apply or_congr_right
  apply or_congr_right
  apply or_congr_right
  apply or_congr_right
  exact ⟨fun ⟨b,p,i,t,k⟩ => ⟨b,p,i,t,t ▸ k⟩,fun ⟨b,p,i,t,k⟩ => ⟨b,p,i,t,t.symm ▸ k⟩⟩

theorem Attached.station (m : D.Attached X pos δ h r d v) (j : Option A.WallIndex)
    (b : Bool) (e : host A.plates.special b (j.getD A.plates.special) = j) :
    faceWall order (pos d) v C j (atEnd (D.frame X pos d j) (δ d) (D.rate j) h r b) :=
  (m.actual j _).mpr (.inr (.inr (.inr (.inr ⟨b,_,b,e,rfl⟩))))

omit [Fintype K] [Fintype U] in
theorem seats (t : A.Upright (X d) (pos d) (δ d) w) (j k : Option A.WallIndex)
    (a : (D.frame X pos d j).plan (D.floorPoint X pos d j k) = A.planFoot (X d) k) :
    (D.frame X pos d j).position (δ d) (D.floorPoint X pos d j k) =
      pos d (A.foundation.floor k) := by
  rw [Frame.position,a]
  obtain ⟨p,q⟩ := t.scale (A.foundation.floor k)
  exact Prod.ext p.symm (Prod.ext q.symm (sub_sub_cancel _ _))

variable (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
variable (m : D.Attached X pos δ h r d v)
include g k u m

theorem Attached.frame (j : Option A.WallIndex) (x : V3) :
    let F := D.frame X pos d j
    let foot := D.floorPoint X pos d j
    faceWall order (pos d) v C j x ↔ ∃ z,
      (z = foot j ∨ z = foot (A.plan.succ j) ∨ z = (0,0) ∨ z = (1,0) ∨
      ∃ b p i, host A.plates.special b p = j ∧ z = slotPoint b i (D.rate j) h r) ∧
      F.position (δ d) z = x := by
  intro F foot
  have z := (g.rising k).1.mount j
  have a : F.position (δ d) (foot j) = pos d (A.foundation.floor j) :=
    seats (D := D) u j _ z.fromA
  have c : F.position (δ d) (foot (A.plan.succ j)) = pos d (A.foundation.floor (A.plan.succ j)) :=
    seats (D := D) u j _ z.fromB
  have l : F.position (δ d) (0,0) = realize (δ d) D.H (D.low X pos d (A.plates.mark j)) := by
    rw [Frame.position,Frame.home,sub_zero]; rfl
  have q : F.position (δ d) (1,0) =
      realize (δ d) D.H (D.low X pos d (A.plates.march (A.plates.mark j))) := by
    rw [Frame.position,WallLine.Frame.away,sub_zero]; rfl
  rw [m.actual]
  constructor
  · rintro (rfl|rfl|rfl|rfl|⟨b,p,i,s,rfl⟩)
    · exact ⟨_,.inl rfl,a⟩
    · exact ⟨_,.inr (.inl rfl),c⟩
    · exact ⟨_,.inr (.inr (.inl rfl)),l⟩
    · exact ⟨_,.inr (.inr (.inr (.inl rfl))),q⟩
    exact ⟨_,.inr (.inr (.inr (.inr ⟨b,p,i,s,rfl⟩))),rfl⟩
  · rintro ⟨z,(rfl|rfl|rfl|rfl|⟨b,p,i,s,rfl⟩),rfl⟩
    · exact .inl a
    · exact .inr (.inl c)
    · exact .inr (.inr (.inl l))
    · exact .inr (.inr (.inr (.inl q)))
    exact .inr (.inr (.inr (.inr ⟨b,p,i,s,rfl⟩)))

theorem Attached.profile (j : Option A.WallIndex) (s : Small (D.rate j) h r) (x : V3)
    (a : faceWall order (pos d) v C j x) :
    ∃ z, Profile (D.rate j) h r z ∧ (D.frame X pos d j).position (δ d) z = x := by
  have t := (g.rising k).1
  obtain ⟨z,e,zx⟩ := (m.frame g k u j x).mp a
  refine ⟨z,?_,zx⟩
  rcases e with rfl|rfl|rfl|rfl|⟨b,p,i,_,rfl⟩
  · exact .inl (Foot.rail ⟨sub_pos.mpr (t.mount j).belowA,.inl (t.inward j)⟩)
  · exact .inl (Foot.rail ⟨sub_pos.mpr (t.mount j).belowB,.inr (t.out j)⟩)
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  exact .inr (.inr (.inr ⟨_,s.shifts b i,rfl⟩))

theorem Attached.special (j : Option A.WallIndex) (t : pair A j)
    (s : Small (D.rate j) h r) :
    let z := D.floorPoint X pos d j j
    let F := D.frame X pos d j
    F.position (δ d) z = pos d (A.point A.root) ∧ Rail z (D.rate j) ∧
    faceWall order (pos d) v C j (pos d (A.point A.root)) ∧
    ∀ x, faceWall order (pos d) v C j x → ∃ y,
      (y = z ∨ Lip (D.rate j) h r y) ∧ F.position (δ d) y = x := by
  intro z F
  have v' := (g.rising k).1
  obtain ⟨l,q⟩ := fixed t
  have eq : D.floorPoint X pos d j (A.plan.succ j) = z := by
    unfold z floorPoint planFoot planZ
    rw [l,q]
  refine ⟨?_,Foot.rail ⟨sub_pos.mpr (v'.mount j).belowA,.inl (v'.inward j)⟩,
    (m.actual j _).mpr (.inl (congrArg (pos d) l.symm)),?_⟩
  · rw [← l]
    exact seats (D := D) u j _ (v'.mount j).fromA
  intro x a
  obtain ⟨y,e,yx⟩ := (m.frame g k u j x).mp a
  refine ⟨y,?_,yx⟩
  rcases e with rfl|rfl|rfl|rfl|⟨b,p,i,_,rfl⟩
  · exact .inl rfl
  · exact .inl eq
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  exact .inr (.inr (.inr ⟨_,s.shifts b i,rfl⟩))

end VertexDecision.Cap.Pins.Parameters

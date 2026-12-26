import VertexDecision.UniversalImprint

noncomputable section
namespace VertexDecision.Universal.Imprint
open Flare Tilt Branches Ten Ten.World UniversalWrite
open Decor (Seating Rims Weld Sound main)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {d : ℕ}
    {r : Rims flip} {a : Sound D} {L : ℚ} {α : ℕ → Turn}

def negative (T : Pose) := decide (Plane.det T.u T.v < 0)

theorem det_sign (T : Pose) : Lock.det T.u T.v = sign (negative T) := by
  have q := Retreat.lagrange T.u T.v
  rw [T.axes.first,T.axes.second,T.axes.perp] at q
  change Plane.det T.u T.v = _
  unfold sign negative
  split
  next z =>
    have k := of_decide_eq_true z
    nlinarith
  next z =>
    have k := of_decide_eq_false (Bool.eq_false_iff.mpr z)
    nlinarith

def bit (s : Seating r a L) (d : ℕ) : Decor.Face D d → Bool
  | .inl _ => false
  | .inr (w,j,i) => negative (s.frame w) ^^ localBit d j i.val

def localMap (s : Seating r a L) (w : Weld D) (x : V2) :=
  embed (s.frame w) (r.old (main flip w false) (Decor.anchor a w)) (s.size w) x

def layout (s : Seating r a L) (d : ℕ) (α : ℕ → Turn) (g : F → V2 → V2) :
    Decor.Face D d → V2 → V2
  | .inl i => g i
  | .inr (w,j,i) => fun x => g (main flip w false)
      (localMap s w (Opening.layout d L α false j i.val x))

def Rigid (g : F → V2 → V2) := ∀ i x y, sq2 (g i x - g i y) = sq2 (x-y)

def Direct (g : F → V2 → V2) :=
  ∀ i x y z, Cell.turn (g i x) (g i y) (g i z) = Cell.turn x y z

variable {g : F → V2 → V2}

theorem length (s : Seating r a L) (d : ℕ) (α : ℕ → Turn) (h : Rigid g)
    (i : Decor.Face D d) (x y : V2) :
    sq2 (layout s d α g i x - layout s d α g i y) = s.scale d i * sq2 (x-y) := by
  rcases i with i|⟨w,j,i⟩
  · simpa only [layout,Seating.scale,Sum.elim_inl,one_mul] using h i x y
  rw [layout,h,localMap,localMap,Fabric.scaled,Opening.layout_rigid]
  rfl

theorem direct (s : Seating r a L) (d : ℕ) (α : ℕ → Turn) (h : Direct g)
    (i : Decor.Face D d) (x y z : V2) :
    let f := layout s d α g i
    Cell.turn (f x) (f y) (f z) = s.scale d i * sign (bit s d i) * Cell.turn x y z := by
  rcases i with i|⟨w,j,i⟩
  · simpa [layout,Seating.scale,bit,sign] using h i x y z
  dsimp only [layout,Seating.scale,Sum.elim_inr,bit]
  rw [h,product]
  let k := Opening.layout d L α false j i.val
  exact (Fabric.area (s.frame w) _ (s.size w) (k y) (k z) (k x)).trans (by
    rw [det_sign]
    change _ * _ * Cell.turn (k x) (k y) (k z) = _
    unfold k
    rw [local_turn]
    ring)

end VertexDecision.Universal.Imprint

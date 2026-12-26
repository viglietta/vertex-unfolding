import VertexDecision.UniversalCanopyStock

noncomputable section
namespace VertexDecision.Universal.Canopy
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet Frame route)
open VertexDecision.Universal.Lattice (unit read rate)
open Distance (Block Rail Box FramePin Bounded Routed)
open Ten.World (Pose)
open Branches Ten.Opening
open Awning (carry layer Short Far chart)
open scoped Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q} {x y : XY}
    {i k : Sheet u h Q} {sense : Sheet u h Q → Bool} {S : TileTime.Stations L sense}
    {big : 40000 ≤ L} {large : 10^9 ≤ u} {s δ ε : ℝ} {D : Design Q s}
    {p q : Frame u h Q} {M : Sheet u h Q → Motion} {A B : Set V2}
    {b j b' j' : Bool} {d l l' : ℕ} {a : ℕ → Turn}


abbrev Row (u : ℤ) (h : 0 < u) (Q : Fin m → Equation (Fin n)) (d : ℕ) :=
  Rail u h Q × Bool × Stock.Arm d

variable {r t : Row u h Q d}

def placeRow (D : Design Q s) (sense : Sheet u h Q → Bool) (L : ℚ)
    (a : ℕ → Turn) (r : Row u h Q d) :=
  traceAt D sense L r.1 d a r.2.1 r.2.2.1 r.2.2.2

def strip (D : Design Q s) (sense : Sheet u h Q → Bool) (L : ℚ)
    (a : ℕ → Turn) (r : Row u h Q d) :=
  layer D sense L r.1 d a r.2.1 r.2.2.1 r.2.2.2

def exitPin (L : ℚ) (r : Row u h Q d) :=
  real2 (Stock.attachment L r.2.2.1 d r.2.2.2)

def Bond (r t : Row u h Q d) :=
  r.1 = t.1 ∧ r.2.1 = t.2.1 ∧ r.2.2.1 = t.2.2.1 ∧ r.2.2.2.val + 1 = t.2.2.2.val

def Stop (r : Row u h Q d) (p : Frame u h Q) := Rail.face r.1 = p ∧ r.2.2.2.val = d+2

def endPin (sense : Sheet u h Q → Bool) (L : ℚ) (r : Row u h Q d) :=
  (Fabric.connectors h Q).side sense L (Regular.edge r.1) (Rail.tip r.1 r.2.1) r.2.2.1

theorem strip_eq (big : 40000 ≤ L) (r : Row u h Q d) :
    placeRow D sense L a r '' Lock.Plate.corners (Stock.rim L d (.inr r.2.2)) =
      strip D sense L a r := layer_eq big _

theorem joint (ok : Decorated d L a) (eq : Bond r t) :
    placeRow D sense L a r (exitPin L r) = placeRow D sense L a t 0 ∧
    convexHull ℝ (strip D sense L a r) ∩ convexHull ℝ (strip D sense L a t) =
      {placeRow D sense L a t 0} := by
  rcases r with ⟨e,b,j,i⟩
  rcases t with ⟨f,c,k,l⟩
  change e = f ∧ b = c ∧ j = k ∧ i.val + 1 = l.val at eq
  obtain ⟨rfl,rfl,rfl,m⟩ := eq
  simp only [placeRow,exitPin,strip,← m]
  exact ⟨pin (by omega),successor ok (by omega)⟩

theorem skips (small : Bounded D (1/100)) (ok : Decorated d L a) (len : Awning.Short d L)
    (ne : r ≠ t) (c : ¬ Bond r t) (c' : ¬ Bond t r) :
    Disjoint (convexHull ℝ (strip D sense L a r)) (convexHull ℝ (strip D sense L a t)) := by
  rcases r with ⟨e,b,j,i⟩
  rcases t with ⟨f,b',j',i'⟩
  simp only [strip]
  by_cases h₁ : e = f
  · subst f
    by_cases h₂ : b = b'
    · subst b'
      by_cases h₃ : j = j'
      · subst j'
        simp only [Bond,true_and,Prod.mk.injEq,ne_eq] at ne c c'
        have u : i.val ≠ i'.val := fun h => ne (Fin.ext h)
        rcases (show i.val+2 ≤ i'.val ∨ i'.val+2 ≤ i.val by omega) with h|h
        · exact Awning.skipped ok h (by omega)
        exact (Awning.skipped ok h (by omega)).symm
      exact Awning.different ok (by omega) (by omega) (.inr h₃)
    exact Awning.different ok (by omega) (by omega) (.inl h₂)
  exact (Awning.rails small ok ok len (by omega) (by omega) h₁).disjoint

theorem capped (ok : Decorated d L a) (eq : Stop r p) :
    placeRow D sense L a r (exitPin L r) = (position D big S p).view (endPin sense L r) ∧
    convexHull ℝ (strip D sense L a r) ∩ convexHull ℝ (face D big S p) =
      {(position D big S p).view (endPin sense L r)} := by
  rcases r with ⟨e,b,j,i⟩
  change Rail.face e = p ∧ i.val = d + 2 at eq
  obtain ⟨rfl,m⟩ := eq
  simp only [placeRow,exitPin,strip,endPin,side_root D big S e d a b j,center_eq big S D e a d b j,m]
  exact ⟨pin le_rfl,successor ok le_rfl⟩

theorem uncapped (small : Bounded D (1/100)) (ok : Allowed d L a δ) (len : Awning.Short d L)
    (g : ¬ Stop r p) :
    Disjoint (convexHull ℝ (strip D sense L a r)) (convexHull ℝ (face D big S p)) := by
  rcases r with ⟨e,b,j,i⟩
  simp only [strip]
  rcases Distance.frame_cases p with ⟨v,rfl⟩|⟨f,rfl⟩
  · exact remote small ok len (by omega)
  rw [center_eq big S D f a d b j]
  by_cases eq : e = f
  · subst f
    have diff : ¬ i.val = d+2 := fun h => g ⟨rfl,h⟩
    exact Awning.skipped ok.toDecorated (by omega) le_rfl
  exact (Awning.rails small ok.toDecorated ok.toDecorated len (by omega) le_rfl eq).disjoint

end VertexDecision.Universal.Canopy

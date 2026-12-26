import VertexDecision.BankOrder
import VertexDecision.RimBank

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare WallLine Outline Patch Filter _root_.Topology Separation Transverse
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
variable {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}

def bankSlot {j : A.Tile} {sel : Nonroot j → Fin 3} (b : Bool)
    (p : A.WallIndex) : A.Bank sel := .inl (if b then Cap.second p else Cap.first p)

def shaft (A : Pins U K R) (b : Bool) (p : A.WallIndex) :=
  let i := A.plates.mark (host A.plates.special b p)
  if b then A.plates.march i else i

def driftAt (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (b : Bool) (p : A.WallIndex) : V2 :=
  let j := host A.plates.special b p
  let F := D.frame X pos 0 j
  (velocity F (D.rate j) b b,velocityY F (D.rate j) b)

theorem slot_drift (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (S : A.Design sel) (b : Bool) (p : A.WallIndex) :
    Drift (fun h => D.reference X pos S h 0 0 0 (bankSlot b p))
      (D.low X pos 0 (shaft A b p)) (D.driftAt X pos b p) := by
  let k := host A.plates.special b p
  let F := D.frame X pos 0 k
  let e := D.low X pos 0 (shaft A b p)
  let a (i : Bool) : V2 := (acceleration F (D.rate k) b i,accelerationY F (D.rate k) b i)
  have left : e = if b then F.q else F.p := by cases b <;> rfl
  have point (i : Bool) (h : ℝ) :
      D.lifted X pos h 0 0 b p i = e + h • D.driftAt X pos b p + h^2 • a i := by
    change F.plan (slotPoint b i (D.rate k) h 0) = _
    rw [left]
    apply Prod.ext
    · rw [locate]
      simp only [a,Prod.fst_add,Prod.smul_fst,smul_eq_mul,apply_ite Prod.fst]
      change _ = _ + h*velocity F (D.rate k) b b + _
      ring
    · rw [locateY]
      simp only [a,Prod.snd_add,Prod.smul_snd,smul_eq_mul,apply_ite Prod.snd]
      change _ = _ + h*velocityY F (D.rate k) b + _
      ring
  have endpt (i : Bool) (h : ℝ) :
      D.reference X pos S h 0 0 0 (bankSlot b p) (if i then 2 else 0) =
        D.lifted X pos h 0 0 b p i := by
    change xy (D.platform X pos (fun _ => 1) S h 0 0 0 (Cap.S b p (if i then 2 else 0))) = _
    rw [platform,peak_post]
    simp [post,Frame.position,xy,realize,lifted,mouthAt]
  intro i
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
  · exact ⟨a false,fun h => (endpt false h).trans (point false h)⟩
  · refine ⟨(2:ℝ)⁻¹ • (a false+a true),fun h => ?_⟩
    change xy (D.platform X pos (fun _ => 1) S h 0 0 0 (Cap.S b p 1)) = _
    rw [platform,peak_slot]
    simp only [xy,realize,one_mul,dips,wedgePoint,point]
    change _ = e + h • D.driftAt X pos b p + _
    apply Prod.ext <;> simp <;> ring
  · exact ⟨a true,fun h => (endpt true h).trans (point true h)⟩

theorem host_id (b : Bool) (p : A.WallIndex) :
    (host A.plates.special b p).getD A.plates.special = p := by
  unfold host
  split
  next e => exact e.2.symm
  next => rfl

theorem Built.slot_pair (g : D.Built X pos δ w ε) {b c : Bool} {p q : A.WallIndex}
    (n : bankSlot (sel := sel) b p ≠ bankSlot c q) :
    Pair (fun h => D.reference X pos S h 0 0 0 (bankSlot b p))
      (fun h => D.reference X pos S h 0 0 0 (bankSlot c q)) := by
  apply (D.slot_drift X pos S b p).distinct (D.slot_drift X pos S c q)
  · intro e
    exact congrArg _ (g.unique 0 e)
  · intro e
    have t := g.shift.different
      (a₁ := (host A.plates.special b p,b,b)) (a₂ := (host A.plates.special c q,c,c)) e
    obtain ⟨r,s⟩ := Prod.mk.inj t
    have e₁ := (host_id b p).symm.trans ((congrArg (fun z => z.getD A.plates.special) r).trans
      (host_id c q))
    exact n (by rw [(Prod.mk.inj s).1,e₁])

end VertexDecision.Cap.Pins.Parameters

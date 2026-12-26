import VertexDecision.UniversalCompassWidth
import VertexDecision.UniversalSouthRise

noncomputable section
namespace VertexDecision.Universal.Compass
open Flare Tilt VertexDecision.Dyadic SmallRoot
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Pins Branches

variable {U K R : Type} {A : Pins U K R} {P : A.Ancestry}
    {C M : R → P2} {w : U → ℝ}

theorem phase (c s : ℝ) (unit : c^2+s^2 = 1) :
    ∃ (b : Bool) (t : ℝ), ∀ z : V2, spin t (if b then -z else z) =
      (c*z.1-s*z.2,s*z.1+c*z.2) := by
  by_cases h : 1+c = 0
  · have k : c = -1 := by linarith
    have j : s = 0 := by rw [k] at unit; nlinarith
    exact ⟨true,0,fun z => by ext <;> simp [k,j]⟩
  let t := s/(1+c)
  have d : 0 < 1+t^2 := by positivity
  have eq : (1+t^2)*(1+c) = 2 := by
    unfold t
    field_simp
    nlinarith
  have l : cosine t = c := by
    rw [cosine,div_eq_iff d.ne']
    linarith
  have r : Tilt.scale t = s := by
    rw [Tilt.scale,div_eq_iff d.ne']
    have z : t*(1+c) = s := div_mul_cancel₀ s h
    rw [← z]
    linear_combination -t*eq
  exact ⟨false,t,fun z => by simp [spin,l,r]⟩

theorem align {a b x y : V2} (p : 0 < sq2 a) (e : sq2 a = sq2 b)
    (f : sq2 x = sq2 y) (g : sq2 (x-a) = sq2 (y-b))
    (i : 0 ≤ Plane.det a x) (j : 0 ≤ Plane.det b y) :
    let c := dot2 a b / sq2 a
    let s := Plane.det a b / sq2 a
    (c*x.1-s*x.2,s*x.1+c*x.2) = y := by
  have k : dot2 a x = dot2 b y := by
    simp [sq2,dot2] at e f g ⊢
    linarith only [e,f,g]
  have h : Plane.det a x = Plane.det b y := by
    apply (sq_eq_sq₀ i j).mp
    rw [Plane.gram,Plane.gram,e,f,k]
  have d : (b.1*dot2 a x-b.2*Plane.det a x,b.2*dot2 a x+b.1*Plane.det a x) =
      (sq2 a*y.1,sq2 a*y.2) := by
    rw [k,h,e]
    ext <;> simp [Plane.det,sq2,dot2] <;> ring
  dsimp only
  ext
  · field_simp
    convert congrArg Prod.fst d using 1; simp [Plane.det,dot2]; ring
  field_simp
  convert congrArg Prod.snd d using 1; simp [Plane.det,dot2]; ring

theorem nonnegative (h : A.ConvexRows (real2 ∘ C)) (x y : R)
    (e : A.owner x = A.owner y) :
    0 ≤ Plane.det (real2 (C (A.along x))-real2 (C x)) (real2 (C y)-real2 (C x)) := by
  by_cases a : y = x
  · simp [a,Plane.det]
  by_cases b : y = A.along x
  · simp [b,Plane.det,mul_comm]
  exact (h x y e a b).le

theorem match_face (h : A.ConvexRows (real2 ∘ C)) (g : A.ConvexRows (real2 ∘ M))
    (m : A.Same C M) (o : R) :
    ∃ (b : Bool) (t : ℝ), ∀ x y, A.owner x = A.owner o → A.owner y = A.owner o →
      spin t (if b then -(real2 (C x)-real2 (C y)) else real2 (C x)-real2 (C y)) =
        real2 (M x)-real2 (M y) := by
  let d (C : R → P2) (x : R) := real2 (C x)-real2 (C o)
  let a := d C (A.along o)
  let z := d M (A.along o)
  have p : 0 < sq2 a := length_pos (sub_ne_zero.mpr
    (h.injective _ _ (A.stays o) (A.plates.next_ne o)))
  have e : sq2 a = sq2 z := (m _ _ (A.stays o)).symm
  have unit : (dot2 a z/sq2 a)^2+(Plane.det a z/sq2 a)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,Plane.gram,← e]
    field_simp
    ring
  obtain ⟨b,t,k⟩ := phase _ _ unit
  have tau (x : R) (l : A.owner x = A.owner o) :
      spin t (if b then -d C x else d C x) = d M x := by
    rw [k]
    apply align p e (m _ _ l).symm _ (nonnegative h o x l.symm) (nonnegative g o x l.symm)
    simpa only [a,z,d,sub_sub_sub_cancel_right] using
      (m _ _ (l.trans (A.stays o).symm)).symm
  refine ⟨b,t,fun x y u v => ?_⟩
  have r : d M x - d M y = real2 (M x)-real2 (M y) := sub_sub_sub_cancel_right ..
  rw [←r,←tau x u,←tau y v]
  cases b <;> ext <;> simp [spin,d] <;> ring

end VertexDecision.Universal.Compass

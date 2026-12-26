import VertexDecision.UniversalDeviceRim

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

open Ten.End
variable {a d r : ℝ} {N : ℕ} [NeZero N] {P : Fin N → V2}

theorem lower (g : Strict P) (k : Fin N) (w : (P k).1 < (P (k+1)).1)
    (l : (P k).2 = d-a*(P k).1) (q : (P (k+1)).2 = d-a*(P (k+1)).1) :
    ∀ v ∈ Set.range P, d ≤ a*v.1+v.2 := by
  rintro _ ⟨j,rfl⟩
  by_cases left : k = j
  · subst j; linarith only [l]
  by_cases right : k+1 = j
  · subst j; linarith only [q]
  have y := g.turns k j left right
  simp only [Plane.det,Prod.fst_sub,Prod.snd_sub,l,q] at y
  apply le_of_not_gt
  intro e
  have k := mul_pos (sub_pos.mpr w) (sub_pos.mpr e)
  linarith only [y,k]

structure Foot (d : ℝ) {N : ℕ} [NeZero N] (P : Fin N → V2) : Prop where
  strict : Strict P
  next : (1:Fin N)+1=2
  third : (2:Fin N)+1=3
  first : (P 0).1 < -3/20
  outer : (P 0).2 = -9/200*d - 17/20*d*(P 0).1
  knee : P 1 = (-3/20,33/400*d)
  pin : P 2 = 0
  last : 0 < (P 3).1
  edge : (P 3).2 = 11/20*d*(P 3).1

theorem Foot.bounds (f : Foot d P) {x : V2} (hx : x ∈ Set.range P) :
    11/20*d*|x.1| ≤ x.2 ∧ -9/200*d ≤ 17/20*d*x.1 + x.2 := by
  have h₀ : (0:Fin N)+1=1 := by simp
  have h₁ := f.next
  have h₂ := f.third
  constructor
  · have u := lower (d:=0) (a:=11/20*d) f.strict 1
      (by rw [h₁,f.knee,f.pin]; norm_num) (by rw [f.knee]; norm_num; ring)
      (by rw [h₁,f.pin];simp) x hx
    have v := lower (d:=0) (a:=-(11/20*d)) f.strict 2
      (by rw [h₂,f.pin]; exact f.last) (by rw [f.pin]; simp)
      (by rw [h₂,f.edge]; ring) x hx
    rcases le_total x.1 0 with q|q
    · rw [abs_of_nonpos q]; linarith only [u]
    rw [abs_of_nonneg q]; linarith only [v]
  exact lower f.strict 0 (by rw [h₀,f.knee];exact f.first) f.outer
    (by rw [h₀,f.knee]; norm_num; ring) _ hx

theorem Foot.roof (big : 40000 ≤ r) (f : Foot (1/r) P) (T : Pose) (p : V2) :
    Ten.Opening.Roof r
      (embed T p (Fabric.factor r) ⁻¹' (embed T p 1 '' Set.range P)) := by
  have pos := Fabric.factor_pos big
  have u : 0 < r := by linarith
  have bounds (x : V2) (hx : embed T p (Fabric.factor r) x ∈ embed T p 1 '' Set.range P) :
      11/20/r*|x.1| ≤ x.2 ∧ -9/20 ≤ 17/20/r*x.1 + x.2 := by
    obtain ⟨y,hy,e⟩ := hx
    have eq : y = Fabric.factor r • x := by
      apply Fabric.unique (T:=T) (o:=p) (show (0:ℝ)<1 by norm_num)
      rw [e]
      ext <;> simp [embed,Lock.place] <;> ring
    rw [eq] at hy
    obtain ⟨g,h⟩ := f.bounds hy
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos pos] at g h
    unfold Fabric.factor at g h
    constructor <;> field_simp at g h ⊢ <;> linarith only [g,h]
  refine ⟨?_,fun x hx => (bounds x hx).1,fun x hx => (bounds x hx).2⟩
  exact ⟨_,Set.mem_range_self 2,by rw [f.pin]; simp [embed,Lock.place]⟩

end VertexDecision.Universal.Device

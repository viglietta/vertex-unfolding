import VertexDecision.UniversalCompassTest

noncomputable section
namespace VertexDecision.Universal.Compass
open Flare Tilt VertexDecision.Dyadic SmallRoot
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

theorem pivot {I : Type} (L : Finset I) (a b : I → ℝ) (p : I)
    (top : ∀ i ∈ L, a i ≤ a p) (tilt : b p ≤ 0) (other : ∃ i ∈ L, 0 < b i) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ L, a i+t*b i ≤ a p+t*b p) ∧
      ∃ q ∈ L, b p < b q ∧ a q+t*b q = a p+t*b p := by
  obtain ⟨i,m,v⟩ := other
  let price (i : I) := (a p-a i)/(b i-b p)
  obtain ⟨q,u,d⟩ := Finset.exists_min_image (L.filter fun i => b p < b i) price
    ⟨i,Finset.mem_filter.mpr ⟨m,tilt.trans_lt v⟩⟩
  obtain ⟨e,g⟩ := Finset.mem_filter.mp u
  have pos : 0 ≤ price q := div_nonneg (sub_nonneg.mpr (top q e)) (sub_nonneg.mpr g.le)
  refine ⟨price q,pos,?_,q,e,g,?_⟩
  · intro i f
    by_cases l : b p < b i
    · have r := (le_div_iff₀ (sub_pos.mpr l)).mp (d i (Finset.mem_filter.mpr ⟨f,l⟩))
      linarith only [r]
    exact add_le_add (top i f) (mul_le_mul_of_nonneg_left (le_of_not_gt l) pos)
  have r : price q*(b q-b p) = a p-a q := div_mul_cancel₀ _ (sub_pos.mpr g).ne'
  linarith only [r]

theorem choose_perp (v z : V2) (unit : sq2 v = 1) :
    ∃ u : V2, dot2 v u = 0 ∧ sq2 u = 1 ∧ dot2 u z ≤ 0 := by
  by_cases h : -v.2*z.1+v.1*z.2 ≤ 0
  · refine ⟨(-v.2,v.1),?_,?_,h⟩
    · simp [dot2];ring
    simp [sq2,dot2] at unit ⊢
    linarith
  refine ⟨(v.2,-v.1),?_,?_,?_⟩
  · simp [dot2];ring
  · simp [sq2,dot2] at unit ⊢
    linarith
  simp only [dot2]
  linarith

theorem wide (S : Set V2) (fin : S.Finite) (z : ∃ a ∈ S, ∃ b ∈ S, a ≠ b)
    {w : ℝ} (h : passes S w) (pos : 0 ≤ w) : ExceedsWidth S w := by
  intro v norm
  by_contra! bad
  let L := fin.toFinset ×ˢ fin.toFinset
  let a (v : V2) (p : V2 × V2) := dot2 v (p.1-p.2)
  have mem (p : V2 × V2) : p ∈ L ↔ p.1 ∈ S ∧ p.2 ∈ S := by simp [L]
  have many : L.Nonempty := by
    obtain ⟨x,u,_⟩ := z
    exact ⟨(x,x),(mem _).mpr ⟨u,u⟩⟩
  obtain ⟨p,pm,d⟩ := Finset.exists_max_image L (a v) many
  obtain ⟨u,perp,l,k⟩ := choose_perp v (p.1-p.2) norm
  obtain ⟨i,g,j,f,r⟩ := positive h pos z u l
  obtain ⟨t,tp,mx0,q,qm,sep,tie⟩ := pivot L (a v) (a u) p d k ⟨(i,j),(mem _).mpr ⟨g,f⟩,r⟩
  let s := v+t • u
  have sl : 1 ≤ sq2 s := by
    have eq : sq2 s = sq2 v + 2*t*dot2 v u + t^2*sq2 u := by
      simp [sq2,dot2,s]; ring
    rw [eq,perp,norm,l]
    nlinarith
  have lin (b) : a s b = a v b+t*a u b := by simp [a,s,dot2];ring
  have mx (b) (m : b ∈ L) : a s b ≤ a s p := by rw [lin,lin]; exact mx0 b m
  have eq : a s q = a s p := by rw [lin,lin,tie]
  obtain ⟨p1,p2⟩ := (mem p).mp pm
  obtain ⟨q1,q2⟩ := (mem q).mp qm
  have side : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dot2 s (x-y) = 0 := by
    have e := mx (p.1,q.2) ((mem _).mpr ⟨p1,q2⟩)
    have e' := mx (q.1,p.2) ((mem _).mpr ⟨q1,p2⟩)
    by_cases same : p.1 = q.1
    · have ne : p.2 ≠ q.2 := fun u => sep.ne (congrArg (a _) (Prod.ext same u))
      refine ⟨_,p2,_,q2,ne,?_⟩
      simp [a,dot2,same] at eq ⊢
      linarith only [eq]
    refine ⟨_,p1,_,q1,same,?_⟩
    simp [a,dot2] at eq e e' ⊢
    linarith only [eq,e,e']
  obtain ⟨x,hx,y,hy,ne,per⟩ := side
  obtain ⟨m,m0,n,n0,no⟩ := witness h x y hx hy ne sl per
  have high : w < a s p := no.trans_le (mx (m,n) ((mem _).mpr ⟨m0,n0⟩))
  rw [lin] at high
  exact (not_lt.mpr (bad _ p1 _ p2)) (high.trans_le
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos tp k)))

end VertexDecision.Universal.Compass

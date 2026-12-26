import VertexDecision.DiskRational
import VertexDecision.DiskHeight
import VertexDecision.VectorCost

noncomputable section
namespace VertexDecision
open Flare

variable {n : ℕ} {x : ℝ} {p : V3}

theorem SmallRat.rational (s : SmallRat n x) : x ∈ DiskSection.rationals :=
  RingHom.mem_fieldRange.mpr s.toRat

theorem SmallRat3.rational (s : SmallRat3 n p) : DiskSection.Over DiskSection.rationals p :=
  ⟨s.1.rational,s.2.1.rational,s.2.2.rational⟩

theorem SmallRat3.box (s : SmallRat3 n p) : Branches.Box (2^n) p :=
  ⟨s.1.le,s.2.1.le,s.2.2.le⟩

namespace DiskSection
open DiskArms

def armBits (n : ℕ) := 68*n+160

def diskBits (n d : ℕ) := 96*n+200+(d+30)*d

namespace Chart

structure Priced (n : ℕ) (c : Chart) : Prop where
  feet : ∀ i, SmallRat3 n (c.anchor i)
  scale : SmallRat n c.M
  bias : SmallRat (4*n+13) c.drift

variable {c : Chart}

namespace Priced

theorem defined (h : c.Priced n) : c.Defined rationals :=
  ⟨fun i => (h.feet i).rational,h.scale.rational,h.bias.rational⟩

theorem sign (_h : c.Priced n) : SmallRat 0 c.sign := by
  rcases c.orient with e|e
  · rw [e]; exact SmallRat.one _
  · rw [e]; exact (SmallRat.one _).neg

theorem origin (h : c.Priced n) : SmallRat3 n c.O := by
  simpa [anchor,world] using h.feet 0

theorem gaps (h : c.Priced n) :
    SmallRat (2*n+1) c.E ∧ SmallRat (2*n+1) (c.E+c.F) ∧ SmallRat (4*n+3) c.F := by
  have p := ((h.feet 1).1.sub h.origin.1).div h.sign
  have r := ((h.feet 2).1.sub h.origin.1).div h.sign
  simp only [anchor,world,add_sub_cancel_left,mul_div_cancel_left₀ _ c.sign_ne] at p r
  exact ⟨p.mono (by omega),r.mono (by omega),by simpa using (r.sub p).mono (show _ ≤ 4*n+3 by omega)⟩

theorem slope (h : c.Priced n) : SmallRat (4*n+2) c.slope := by
  have z := ((h.feet 2).2.1.sub h.origin.2.1).div h.gaps.2.1
  simp only [anchor,world,add_sub_cancel_left,mul_div_cancel_right₀ _
    (add_pos c.E_pos c.positive).ne'] at z
  exact z.mono (by omega)

theorem offset (h : c.Priced n) : SmallRat (8*n+5) c.μ := by
  have z := ((h.feet 1).2.1.sub h.origin.2.1).div h.gaps.1
  simp only [anchor,world,add_sub_cancel_left,add_div,mul_div_cancel_right₀ _ c.E_pos.ne'] at z
  simpa using (z.sub h.slope).mono (show _ ≤ 8*n+5 by omega)

theorem ratio (h : c.Priced n) : SmallRat (6*n+5) c.h := by
  have z := h.gaps.1.div h.gaps.2.2
  simp only [E,mul_div_cancel_left₀ _ c.positive.ne'] at z
  simpa using (z.sub (SmallRat.one 0)).mono (show _ ≤ 6*n+5 by omega)

theorem plane (h : c.Priced n) :
    SmallRat (24*n+15) c.g.1 ∧ SmallRat (16*n+10) c.g.2 := by
  have p := ((h.feet 1).2.2.sub h.origin.2.2).div h.gaps.1
  have r := ((h.feet 2).2.2.sub h.origin.2.2).div h.gaps.2.1
  have u : SmallRat (4*n+2) (c.g.1*c.sign+c.g.2*(c.slope+c.μ)) := by
    convert p.mono (show _ ≤ 4*n+2 by omega) using 1
    simp only [anchor,world]
    field_simp [c.E_pos.ne']
    ring
  have v : SmallRat (4*n+2) (c.g.1*c.sign+c.g.2*c.slope) := by
    convert r.mono (show _ ≤ 4*n+2 by omega) using 1
    simp only [anchor,world]
    field_simp [(add_pos c.E_pos c.positive).ne']
    ring
  have y : SmallRat (16*n+10) c.g.2 := by
    have z := (u.sub v).div h.offset
    rw [show c.g.1*c.sign+c.g.2*(c.slope+c.μ)-(c.g.1*c.sign+c.g.2*c.slope) = c.g.2*c.μ by ring,
      mul_div_cancel_right₀ _ c.off] at z
    exact z.mono (by omega)
  have x := (v.sub (y.mul h.slope)).div h.sign
  rw [add_sub_cancel_right,mul_div_cancel_right₀ _ c.sign_ne] at x
  exact ⟨x.mono (by omega),y⟩

private theorem nodes : ∀ i : Index, |(node i).x| ≤ 2^15 ∧
    |(node i).y| ≤ 2^15 ∧ |(node i).rise| ≤ 2^15 := by decide

theorem rate (h : c.Priced n) (i : Index) : SmallRat3 (65*n+155) (c.rate i) := by
  have a : SmallRat 12 3000 := by simpa using SmallRat.nat 3000 (n:=12) (by decide)
  have v : SmallRat (n+27) (c.vx i) :=
    ((h.scale.mul (SmallRat.int _ (nodes i).1)).div a).mono (by omega)
  have x := h.sign.mul v
  have y : SmallRat (24*n+98) (c.vy i) :=
    ((h.bias.add (h.slope.mul v)).add (((h.offset.mul h.scale).mul
      ((SmallRat.int _ (nodes i).2.1).add ((SmallRat.int _ (nodes i).2.2).mul h.ratio))).div a)).mono
        (by omega)
  have z := ((SmallRat.one 0).add (h.plane.1.mul x)).add (h.plane.2.mul y)
  exact ⟨x.mono (by omega),y.mono (by omega),z.mono (by omega)⟩

theorem foot (h : c.Priced n) (i : Index) : SmallRat3 n (c.foot i) := by
  rw [c.foot_eq]
  exact h.feet _

theorem point (h : c.Priced n) {t : ℝ} (ht : SmallRat n t) (i : Index) :
    SmallRat3 (armBits n) (c.point t i) :=
  ((h.foot i).add ((h.rate i).smul ht)).mono (by unfold armBits; omega)

theorem tip (h : c.Priced n) {d k : ℕ} {q : ℝ} (hq : SmallRat n q) (hk : k ≤ d)
    (j : Fin 29) : SmallRat3 (diskBits n d) (c.candidate q (Branches.diskHeight (armBits n) d k) j) := by
  have a : SmallRat 8 200 := by simpa using SmallRat.nat 200 (n:=8) (by decide)
  have v : SmallRat (5*n+27) (c.tipDrift q j) :=
    (h.bias.add ((SmallRat.nat j.val (n:=5) (by omega)).div (a.mul hq))).mono (by omega)
  have s : SmallRat3 (21*n+38) (velocity c.g 0 (c.tipDrift q j)) := by
    refine ⟨SmallRat.zero _,v.mono (by omega),?_⟩
    simp only [velocity,mul_zero,add_zero]
    exact ((SmallRat.one 0).add (h.plane.2.mul v)).mono (by omega)
  rw [candidate_ray]
  exact (h.origin.add (s.smul (SmallRat.two.pow (armBits n+(d+30)*k)))).mono
    (by have z := Nat.mul_le_mul_left (d+30) hk; unfold armBits diskBits; omega)

end Priced

end Chart

variable {F D : Type} {walls : F → V3 → Prop} {rim : D → Fin 3 → V3}
    {rank : D → ℝ} {M q : ℝ}

theorem Spacing.priced (s : Spacing M q walls rim rank) (f : Frames walls rim)
    (hM : SmallRat n M) (hq : SmallRat n q) (hr : ∀ d, SmallRat n (rank d))
    (h : ∀ d i, SmallRat3 n (rim d i)) :
    ∃ (σ : D → Order) (c : D → Chart),
      ∀ d, Placed M q walls (rim d) (rank d) (σ d) (c d) ∧ (c d).Priced n := by
  choose σ c hc grid using s.place_grid f
  refine ⟨σ,c,fun d => ⟨hc d,?_,?_,?_⟩⟩
  · rw [(hc d).exact]
    exact fun i => h d _
  · rwa [(hc d).scale]
  · obtain ⟨j,a⟩ := grid d
    rw [a]
    have sixty : SmallRat 6 60 := by simpa using SmallRat.nat 60 (n:=6) (by decide)
    exact (((((SmallRat.two.mul (hr d)).sub hq).sub (SmallRat.one 0)).div
      (SmallRat.two.mul hq)).add
      ((SmallRat.nat j.val (n:=2) (by omega)).div (sixty.mul hq))).mono (by omega)

end DiskSection
end VertexDecision

import VertexDecision.DiskStock

noncomputable section
namespace VertexDecision.Branches
open Flare Cap Cap.Links DiskSection
open scoped Classical

variable {D E : Type} {b d k j : ℕ} {x y : V3} {r s : ℝ}

structure Box (r : ℝ) (x : V3) : Prop where
  X : |x.1| ≤ r
  Y : |x.2.1| ≤ r
  Z : |x.2.2| ≤ r

theorem Box.mono (h : Box r x) (le : r ≤ s) : Box s x :=
  ⟨h.X.trans le,h.Y.trans le,h.Z.trans le⟩

theorem Box.diameter (a : Box r x) (c : Box r y) : sq3 (x-y) ≤ (4*r)^2 := by
  have bound (u v : ℝ) (p : |u| ≤ r) (q : |v| ≤ r) : (u-v)^2 ≤ (2*r)^2 := by
    apply sq_le_sq.mpr
    have pos := (abs_nonneg u).trans p
    rw [abs_of_nonneg (show 0 ≤ 2*r by positivity)]
    exact (abs_sub u v).trans (by linarith only [p,q])
  simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub]
  linarith only [bound _ _ a.X c.X,bound _ _ a.Y c.Y,bound _ _ a.Z c.Z,sq_nonneg r]

def diskHeight (b d k : ℕ) : ℝ := 2^(b+(d+30)*k)

theorem diskHeight.base : diskHeight b d 0 = 2^b := by simp [diskHeight]

theorem diskHeight.mono (h : k ≤ j) : diskHeight b d k ≤ diskHeight b d j := by
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem diskHeight.one : 1 ≤ diskHeight b d k :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem diskHeight.pos : 0 < diskHeight b d k := zero_lt_one.trans_le one

theorem diskHeight.first : (2:ℝ)^b ≤ diskHeight b d k := by
  rw [← base (d := d)]
  exact mono (Nat.zero_le k)

theorem diskHeight.large :
    (10000000:ℝ)*((d:ℝ)+1)*diskHeight b d k ≤ diskHeight b d (k+1) := by
  have dn : (d:ℝ)+1 ≤ 2^d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
  have e : b+(d+30)*(k+1) = d+30+(b+(d+30)*k) := by ring
  unfold diskHeight
  rw [e,pow_add (2:ℝ) (d+30),pow_add (2:ℝ) d]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [dn,show (0:ℝ) ≤ 2^d by positivity]

theorem diskHeight.far : 200*(2:ℝ)^b ≤ diskHeight b d (k+1) := by
  apply le_trans _ large
  linarith only [first (b:=b) (d:=d) (k:=k),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (pos (b:=b) (d:=d) (k:=k)).le,
    pos (b:=b) (d:=d) (k:=k)]

theorem diskHeight.budget {z : ℕ} (h : z ≤ 57*d) :
    20*((27:ℝ)+1)*(1+z*(4*(4*diskHeight b d k))) ≤ diskHeight b d (k+1)/2 := by
  have e : (z:ℝ) ≤ 57*d := by exact_mod_cast h
  linarith only [large (b:=b) (d:=d) (k:=k),one (b:=b) (d:=d) (k:=k),
    mul_le_mul_of_nonneg_right e (pos (b:=b) (d:=d) (k:=k)).le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (pos (b:=b) (d:=d) (k:=k)).le]

theorem Tall.bound {O W A : V3} {T : ℝ} (h : Tall O W T)
    (tp : 0 < T) (o : Box r O) (a : Box r A) (e : 200*r ≤ T) :
    HighTip (W-A) ∧ T/2 ≤ (W-A).2.2 := by
  have z : 100*|O.2.2-A.2.2| ≤ T := by linarith only [e,o.Z,a.Z,abs_sub O.2.2 A.2.2]
  have x : 100*|O.1-A.1| ≤ T := by linarith only [e,o.X,a.X,abs_sub O.1 A.1]
  have y : 100*|O.2.1-A.2.1| ≤ T := by linarith only [e,o.Y,a.Y,abs_sub O.2.1 A.2.1]
  have vz : 89*T ≤ 100*(W.2.2-A.2.2) := by
    linarith only [z,h.height,neg_le_abs (O.2.2-A.2.2)]
  simp only [Prod.snd_sub]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact (show 0 < W.2.2-A.2.2 by linarith only [vz,tp])
  · change 10*|W.1-A.1| ≤ W.2.2-A.2.2
    linarith only [tp,vz,x,h.longitudinal,abs_sub_le W.1 O.1 A.1]
  · change |W.2.1-A.2.1| ≤ 3*(W.2.2-A.2.2)
    linarith only [tp,vz,y,h.transverse,abs_sub_le W.2.1 O.2.1 A.2.1]
  · linarith only [vz,tp]

namespace Dock
variable (m : Dock D E)

def depth (d : D) :=
  if h : ∃ u, m.away u ∧ m.G.port u = d then (m.G.region h.choose).ncard else 1

theorem away_unique {u v : End E} (a : m.away u) (c : m.away v)
    (e : m.G.port u = m.G.port v) : u = v := by
  by_cases h : u.1 = v.1
  · exact sameEnd m.tree h e
  have exit : m.G.exit u v := ⟨e,h⟩
  by_cases hit : m.G.port (m.s,false) ∈ m.G.region v
  · have eq := c _ rfl hit
    exact (a v (congrArg Prod.fst eq.symm) (e ▸ m.G.here u)).symm
  · have oth : m.G.port (m.s,false) ∈ m.G.region (opp v) :=
      Classical.byContradiction (fun z => hit ((opposite m.tree v _).mpr z))
    have eq := a _ rfl (child_sub m.tree exit oth)
    exact c u (congrArg Prod.fst eq.symm) (e.symm ▸ m.G.here v)

theorem depth_eq {u : End E} (a : m.away u) :
    m.depth (m.G.port u) = (m.G.region u).ncard := by
  have h : ∃ v, m.away v ∧ m.G.port v = m.G.port u := ⟨u,a,rfl⟩
  simp only [depth,dite_eq_left h,m.away_unique h.choose_spec.1 a h.choose_spec.2]

variable [Fintype D]

theorem depth_pos (d : D) : 0 < m.depth d := by
  unfold depth
  split
  · rename_i h
    have u := m.branch_bound h.choose
    omega
  · exact Nat.one_pos

theorem depth_le (d : D) : m.depth d ≤ Fintype.card D := by
  unfold depth
  split
  · rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  · let _ : Nonempty D := ⟨d⟩
    exact Fintype.card_pos

end Dock

def Pack.Sized (p : Pack) (r : ℝ) := ∀ i x, p.shape i x → Box r x

theorem Pack.Sized.mono {p : Pack} (h : p.Sized r) (e : r ≤ s) : p.Sized s :=
  fun i x t => (h i x t).mono e

theorem Pack.single_size {p : Pack} {f : V3 → Prop} (o : p.owns f)
    (e : p.size = 1) (h : ∀ x, f x → Box r x) : p.Sized r := by
  obtain ⟨i,rfl⟩ := o
  let _ := p.finite
  rw [Pack.size,Nat.card_eq_fintype_card] at e
  obtain ⟨j,k⟩ := Fintype.card_eq_one_iff.mp e
  intro l x a
  rw [(k l).trans (k i).symm] at a
  exact h x a

end VertexDecision.Branches

import VertexDecision.LowApprox

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Plane Cell Filter _root_.Topology

def phase (a b : V2) (x : ℝ) := (x-a.1)/(b.1-a.1)
def blend (a b t : ℝ) := a + t*(b-a)
def raise (a b : V2) (u v slope x z : ℝ) : V2 :=
  (x,blend a.2 b.2 (phase a b x) - slope * (b.1-a.1) * (z - blend u v (phase a b x)))

variable {a b p q : V2} {u v slope x z H : ℝ}

theorem first (a b : V2) (u v slope x z : ℝ) : (raise a b u v slope x z).1 = x := rfl

theorem sits (d : a.1 ≠ b.1) {t : ℝ} : phase a b (a+t • (b-a)).1 = t := by
  simp [phase]
  exact mul_div_cancel_right₀ t (sub_ne_zero.mpr d.symm)

theorem anchored (d : a.1 ≠ b.1) (a0 : Along a b p) (u v H : ℝ) :
    raise a b u v 0 p.1 H = p := by
  obtain ⟨t,_,_,rfl⟩ := a0
  rw [raise,sits d]
  ext <;> simp [blend]

theorem atA (a b : V2) (u v slope : ℝ) : raise a b u v slope a.1 u = a := by
  simp [raise,phase,blend]

theorem atB (d : a.1 ≠ b.1) (u v slope : ℝ) : raise a b u v slope b.1 v = b := by
  simp [raise,phase,blend,div_self (sub_ne_zero.mpr d.symm)]

theorem exact (a0 : ScalarQ a.1 ∧ ScalarQ a.2) (b0 : ScalarQ b.1 ∧ ScalarQ b.2)
    (cu : ScalarQ u) (cv : ScalarQ v) (cL : ScalarQ slope) (cx : ScalarQ x) (cz : ScalarQ z) :
    ScalarQ (raise a b u v slope x z).1 ∧ ScalarQ (raise a b u v slope x z).2 := by
  have t := (cx.sub a0.1).div (b0.1.sub a0.1)
  exact ⟨cx,(a0.2.add (t.mul (b0.2.sub a0.2))).sub
    ((cL.mul (b0.1.sub a0.1)).mul (cz.sub (cu.add (t.mul (cv.sub cu)))))⟩

theorem tends {I : Type} {L : Filter I} {A B : I → V2} {U V R X Z : I → ℝ}
    (d : a.1 ≠ b.1) (pa : Tendsto A L (𝓝 a)) (pb : Tendsto B L (𝓝 b))
    (pu : Tendsto U L (𝓝 u)) (pv : Tendsto V L (𝓝 v)) (pr : Tendsto R L (𝓝 slope))
    (px : Tendsto X L (𝓝 x)) (pz : Tendsto Z L (𝓝 z)) :
    Tendsto (fun i => raise (A i) (B i) (U i) (V i) (R i) (X i) (Z i))
      L (𝓝 (raise a b u v slope x z)) := by
  have pt := (px.sub pa.fst_nhds).div (pb.fst_nhds.sub pa.fst_nhds) (sub_ne_zero.mpr d.symm)
  exact px.prodMk_nhds ((pa.snd_nhds.add (pt.mul (pb.snd_nhds.sub pa.snd_nhds))).sub
    ((pr.mul (pb.fst_nhds.sub pa.fst_nhds)).mul (pz.sub (pu.add (pt.mul (pv.sub pu))))))

theorem det_raise (d : a.1 ≠ b.1) (u v slope x y z w k e : ℝ) :
    Cell.turn (raise a b u v slope x w) (raise a b u v slope y k) (raise a b u v slope z e) =
      slope*(b.1-a.1)*((z-x)*(k-w) - (y-x)*(e-w)) := by
  have h := sub_ne_zero.mpr d.symm
  simp [Cell.turn,det,raise,phase,blend]
  field_simp
  ring

def Trim (a b p q : V2) := 0 < phase a b p.1 ∧ phase a b p.1 < phase a b q.1 ∧
  phase a b q.1 < 1

theorem Trim.keep {I : Type} {L : Filter I} {A B P Q : I → V2}
    (h : Trim a b p q) (d : a.1 ≠ b.1)
    (pa : Tendsto A L (𝓝 a)) (pb : Tendsto B L (𝓝 b))
    (pp : Tendsto P L (𝓝 p)) (pq : Tendsto Q L (𝓝 q)) :
    ∀ᶠ i in L, Trim (A i) (B i) (P i) (Q i) := by
  have hp := (pp.fst_nhds.sub pa.fst_nhds).div (pb.fst_nhds.sub pa.fst_nhds)
    (sub_ne_zero.mpr d.symm)
  have hq := (pq.fst_nhds.sub pa.fst_nhds).div (pb.fst_nhds.sub pa.fst_nhds)
    (sub_ne_zero.mpr d.symm)
  exact (hp.eventually (lt_mem_nhds h.1)).and
    ((hp.eventually_lt hq h.2.1).and (hq.eventually (gt_mem_nhds h.2.2)))

theorem trim_inset (d : a.1 ≠ b.1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Trim a b (Compass.inset a b t) (Compass.inset b a t) := by
  have f : Continuous (fun t => phase a b (Compass.inset a b t).1) := by
    unfold phase Compass.inset
    fun_prop
  have g : Continuous (fun t => phase a b (Compass.inset b a t).1) := by
    unfold phase Compass.inset
    fun_prop
  have k : phase a b (Compass.inset a b 0).1 < phase a b (Compass.inset b a 0).1 := by
    simp [phase,Compass.inset,div_self (sub_ne_zero.mpr d.symm)]
  have e : a ≠ b := fun u => d (congrArg Prod.fst u)
  filter_upwards [Compass.approach e,Compass.approach e.symm,
    (f.continuousAt.eventually_lt g.continuousAt k).filter_mono nhdsWithin_le_nhds] with t i j h
  obtain ⟨r,pr,_,u⟩ := i
  obtain ⟨s,_,ps,v⟩ := j.reverse
  exact ⟨by rw [u,sits d]; exact pr,h,by rw [v,sits d]; exact ps⟩

end VertexDecision.Cap.WallLine

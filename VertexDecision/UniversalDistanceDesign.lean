import VertexDecision.UniversalDistancePitch

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

def Bounded (D : Design Q s) (r : ℝ) :=
  ∀ v : Node, v.used (n+3*m) → Slide.Near r (D.pos v)

def allowance (k : ℕ) (s : ℝ) := ((k:ℝ)+1)*(4*s^4)

theorem small_body (D : Design Q s) (sm : VertexDecision.Array.Small D.pts (n+3*m) (s^4)) :
    Bounded D (allowance (n+3*m) s) := by
  have pos : 0 ≤ 4*s^4 := by positivity
  have h : ((n+3*m:ℕ):ℝ)*(4*s^4) ≤ allowance (n+3*m) s := by
    unfold allowance
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_right pos
  rintro (⟨i,j⟩|⟨i,j⟩) used
  · rw [D.pos_main]
    have a := sm i used.1 j used.2
    exact ⟨a.1.trans h,a.2.trans h⟩
  rw [D.pos_aux]
  have w := VertexDecision.Array.extra_step D.layout.1 used.1 used.2.le
  have eq := sub_eq_iff_eq_add.mp w
  rw [eq]
  have t := sm (i+1) used.1 j used.2.le
  simp only [Slide.Near,Prod.fst_add,Prod.snd_add,zero_add]
  refine ⟨t.1.trans h,?_⟩
  unfold allowance
  rw [add_mul,one_mul,add_comm (_*_) (4*s^4)]
  exact (abs_add_le _ _).trans (add_le_add (D.localSteps i used.1).1 t.2)

theorem small_design (h : Tiny s) (sat : VertexDecision.Array.Satisfiable Q) :
    ∃ D : Design Q s, Bounded D (allowance (n+3*m) s) := by
  have w := VertexDecision.Array.Scale.fourth h.1 h.sm
  obtain ⟨p,x,y,z⟩ := VertexDecision.Array.realize w.positive w.tiny sat
  exact ⟨⟨h,p,x,y⟩,small_body _ z⟩

theorem allowance_bound {k : ℕ} (hu : 10^9 ≤ u) (size : (k:ℤ) ≤ u) :
    allowance k (rate u) ≤ 1/100 := by
  have h := Lattice.tiny hu
  have lo : 1 ≤ (u:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ u by omega)
  have hi : (k:ℝ) ≤ (u:ℝ) := by exact_mod_cast size
  have key : (u:ℝ)*rate u = 1 := by
    unfold rate
    field_simp
  have pos := h.1
  calc
    _ ≤ (2*(u:ℝ))*(4*rate u^4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8*rate u^3 := by
      calc
        _ = 8*((u:ℝ)*rate u)*rate u^3 := by ring
        _ = _ := by rw [key,mul_one]
    _ ≤ _ := by
      have a := pow_le_pow_left₀ pos.le h.2 3
      linarith only [a]

theorem short_design (hu : 10^9 ≤ u) (size : ((n+3*m:ℕ):ℤ) ≤ u)
    (sat : VertexDecision.Array.Satisfiable Q) :
    ∃ D : Design Q (rate u), Bounded D (1/100) := by
  obtain ⟨D,b⟩ := small_design (Lattice.tiny hu) sat
  have cap := allowance_bound hu size
  exact ⟨D,fun v h => ⟨(b v h).1.trans cap,(b v h).2.trans cap⟩⟩

theorem Bounded.center {D : Design Q s} (h : Bounded D r) (l : p.Used (n+3*m)) :
    dist (p.centerAt D.F D.W) (focus p.slot p.num) ≤ r := by
  rw [← near_iff,D.offset,add_sub_cancel_left]
  exact h _ (Port.support l)

theorem address_drift {D : Design Q s} (h : Bounded D (1/100)) (ne : a ≠ b) :
    79998/100 ≤ dist (a.val.port.centerAt D.F D.W) (b.val.port.centerAt D.F D.W) := by
  have l : dist (site a) (a.val.port.centerAt D.F D.W) ≤ 1/100 :=
    (dist_comm _ _).trans_le (h.center a.val.use)
  have k : dist (b.val.port.centerAt D.F D.W) (site b) ≤ 1/100 := h.center b.val.use
  linarith only [l,k,address_pitch ne,dist_triangle4 (site a) (a.val.port.centerAt D.F D.W)
    (b.val.port.centerAt D.F D.W) (site b)]

end VertexDecision.Universal.Distance

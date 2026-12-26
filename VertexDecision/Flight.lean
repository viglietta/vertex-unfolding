import VertexDecision.Rods

noncomputable section
namespace VertexDecision.Trace
open Flare Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m L : ℕ} {Q : Fin m → Equation (Fin n)} {s b : ℝ}
   {F W : Bodies} {a d : Pt} {v w : Node} {p q : Port} {k j : ℤ} {r t : RodKind}

def Located (v : Node) (a : Pt) :=
  |a.1-20480*(v.col:ℤ)| ≤ 31000 ∧ |a.2-20480*(v.row:ℤ)| ≤ 31000

theorem on_pad {A : Plans} (h : a ∈ carrier L A v) : Located v a :=
  ⟨(location h).1.trans (by decide),(location h).2.trans (by decide)⟩

theorem Port.located (use : p.Used L) (i : 0 ≤ k) (h : k ≤ 46) : Located p.owns (p.point k) := by
  have x := location (Port.end_mem use)
  have z := p.distance k 46
  simp only [Located,abs_eq_max_neg] at x z ⊢
  omega

theorem Port.central (use : p.Used L) : Located p.owns p.base := by
  simpa using Port.located use (k := 0) (by decide) (by decide)

private theorem shrink {z R : ℝ} {a d : ℤ} {i j : ℕ}
    (l : |a-20480*(i:ℤ)| ≤ 31000) (r : |d-20480*(j:ℤ)| ≤ 31000)
    (travel : |z| ≤ |(i:ℝ)-j|+2) (cap : R ≤ 500)
    (low : -R ≤ 2*(a:ℝ)-2*(d:ℝ)+z) (high : 2*(a:ℝ)-2*(d:ℝ)+z ≤ R) :
    |(a:ℝ)-d| ≤ (R+5)/2 := by
  have x : |(a:ℝ)-20480*(i:ℝ)| ≤ 31000 := by exact_mod_cast l
  have y : |(d:ℝ)-20480*(j:ℝ)| ≤ 31000 := by exact_mod_cast r
  rw [abs_le] at x y travel
  have bound : |(i:ℝ)-j| ≤ 3 := by
    rcases le_total (i:ℝ) j with h|h
    · have e : (j:ℝ)-i < 4 := by
        rw [abs_of_nonpos (sub_nonpos.mpr h)] at travel
        linarith
      have v : j < i+4 := by exact_mod_cast (show (j:ℝ) < i+4 by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [(show (j:ℝ) ≤ i+3 by exact_mod_cast (by omega : j ≤ i+3))]
    · have e : (i:ℝ)-j < 4 := by
        rw [abs_of_nonneg (sub_nonneg.mpr h)] at travel
        linarith
      have v : i < j+4 := by exact_mod_cast (show (i:ℝ) < j+4 by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [(show (i:ℝ) ≤ j+3 by exact_mod_cast (by omega : i ≤ j+3))]
  rw [abs_le]
  constructor <;> linarith

theorem from_move {R : ℝ} {c : ℤ} (h : Deltas F W L) (u : v.used L) (e : w.used L)
    (l : Located v a) (r : Located w d) (sm : R ≤ 500) (wide : (R+5)/2 < c)
    (close : Near R (moved F W v a - moved F W w d)) : near c a d := by
  obtain ⟨x,y⟩ := travel_box h u e
  simp only [Prod.fst_sub,Prod.snd_sub] at x y
  simp only [moved,center,Near,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,abs_le] at close
  constructor
  · have k := shrink l.1 r.1 x sm (by linarith) (by linarith)
    exact_mod_cast (lt_of_le_of_lt k wide)
  · have k := shrink l.2 r.2 y sm (by linarith) (by linarith)
    exact_mod_cast (lt_of_le_of_lt k wide)

theorem Port.disjoint_at (h : 2 ≤ k) (k' : k ≤ 45) (i : 2 ≤ j) (j' : j ≤ 45)
    (close : near 4 (p.point k) (q.point j)) : p=q := by
  have b := p.short (show |k| < 46 by rw [abs_of_pos (by omega)]; omega)
  have d := q.short (show |j| < 46 by rw [abs_of_pos (by omega)]; omega)
  obtain ⟨u,v⟩ := bands (((b.flip.plus close).plus d).mono (by decide))
  by_cases eq : p.left=q.left
  · cases p; cases q
    simp only at u v eq
    rw [u,v,eq]
  have other : q = p.peer := by
    obtain ⟨a,b,c⟩ := p
    obtain ⟨d,e,f⟩ := q
    simp only at u v eq
    rw [← u, ← v]
    cases c <;> cases f <;> simp_all [peer]
  rw [other,peer_point] at close
  have w := p.distance k (-j)
  simp only [near,abs_eq_max_neg] at close w
  omega

theorem Port.near_end (h : 2 ≤ k) (k' : k ≤ 45) (tile : a ∈ carrier L designs v)
    (close : near 4 a (p.point k)) : near 44 a (p.point 46) := by
  have m : ¬ near 46 a p.base := free tile p.slot p.num
  have lo : 42 ≤ k := by
    by_contra! bad
    exact m ((close.plus (p.short (show |k| < 42 by rw [abs_of_pos (by omega)]; omega))).mono (by decide))
  have q := p.distance k 46
  simp only [near,abs_eq_max_neg] at close q ⊢
  omega

theorem short_gap {x y : V2} (d : ¬ Near 2 (x-y)) :
    x.1+2 ≤ y.1 ∨ y.1+2 ≤ x.1 ∨ x.2+2 ≤ y.2 ∨ y.2+2 ≤ x.2 := by
  by_contra! bad
  apply d
  simp only [Near,Prod.fst_sub,Prod.snd_sub,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem wires_clear (scale : Scale s b) (H : Board Q F W s b) (l : p.Used (n+3*m))
    (u : q.Used (n+3*m)) (a : r.wire k) (d : t.wire j) (ne : p ≠ q ∨ k ≠ j) :
    Apart (p.movedWire r s F W k) (q.movedWire t s F W j) := by
  have i := r.bounds.1.trans a.1
  have f := t.bounds.1.trans d.1
  have ii := a.2
  have ff := d.2
  apply (Port.wire_within scale H l _ _).gap (Port.wire_within scale H u _ _)
  by_cases eq : p=q
  · subst q
    apply same_gap _ F W p.owns
    intro e
    have g := Port.unique (by omega) (by omega) (by omega) (by omega) e
    exact ne.elim (fun z => z rfl) (fun z => z g.2)
  apply short_gap
  intro close
  have e := from_move (small_steps scale H) (Port.support l) (Port.support u)
    (Port.located l (by omega) (by omega)) (Port.located u (by omega) (by omega))
    (by norm_num) (by norm_num : ((2:ℝ)+5)/2 < ((4:ℤ):ℝ)) close
  exact eq (Port.disjoint_at i a.2 f d.2 e)

theorem wire_pad (scale : Scale s b) (H : Board Q F W s b) (act : Port → Prop)
    (l : p.Used (n+3*m)) (u : v.used (n+3*m)) (h : r.wire k)
    (tile : a ∈ carrier (n+3*m) designs v) :
    Apart (movedPad (n+3*m) act v s F W a) (p.movedWire r s F W k) := by
  have i := r.bounds.1.trans h.1
  have j := h.2
  apply (pad_within scale H a act u).gap (Port.wire_within scale H l _ _)
  by_cases eq : v=p.owns
  · subst v
    apply same_gap _ F W p.owns
    rintro rfl
    exact p.unused (by rw [abs_of_pos (by omega)]; omega) tile
  apply short_gap
  intro close
  have e := from_move (small_steps scale H) u (Port.support l) (on_pad tile)
    (Port.located l (by omega) (by omega)) (by norm_num) (by norm_num : ((2:ℝ)+5)/2 < ((4:ℤ):ℝ)) close
  exact eq (Port.exclusive l tile (Port.near_end i j tile e))

end VertexDecision.Trace

import VertexDecision.UniversalOpenBounds

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn} {f : ℝ → ℕ → Turn}

def reach (L : ℝ) (j : Bool) := if j then L else 2*L
def gain (L : ℝ) (j : Bool) := if j then 11/20/L else 17/20/L
def base (j : Bool) : ℝ := if j then 0 else -9/20
def normal (L : ℝ) (j : Bool) : V2 := (signX j (gain L j),1)
def place (L : ℝ) (j : Bool) := World.chart j (reach L j) (World.key L j)
def move (m : ℕ) (L : ℝ) (j : Bool) (a : ℕ → Turn) (i : ℕ) :=
  place L j ∘ draw m L j a i
def points (m : ℕ) (L : ℝ) (j : Bool) (a : ℕ → Turn) (i : ℕ) :=
  move m L j a i '' raw m L j i

theorem place_rigid (L : ℝ) (j : Bool) (x y : V2) :
    sq2 (place L j x - place L j y) = sq2 (x-y) := by
  cases j <;> simp [place,World.chart,World.mirror,signX,sq2,dot2]
  ring

theorem move_rigid (m : ℕ) (L : ℝ) (j : Bool) (a : ℕ → Turn) (i : ℕ) (x y : V2) :
    sq2 (move m L j a i x - move m L j a i y) = sq2 (x-y) := by
  simp only [move,Function.comp_apply,place_rigid,draw_rigid]

theorem target (big : 40000 ≤ L) (j : Bool) :
    (reach L j+2)*gain L j+base j = 12/5-(reach L j+2)*World.key L j := by
  obtain ⟨_,_,_,u,_,v⟩ := design big
  cases j
  · simpa [reach,gain,base,World.key,sub_eq_add_neg,neg_div] using u
  simpa [reach,gain,base,World.key] using v

theorem tilt (big : 40000 ≤ L) (j : Bool) :
    0 < gain L j ∧ gain L j ≤ 1/40000 := by
  have p : 0 < L := by linarith
  cases j <;> simp only [gain,Bool.false_eq_true,ite_false,ite_true] <;>
    exact ⟨by positivity,(div_le_iff₀ p).mpr (by linarith)⟩

theorem score_place (L : ℝ) (j : Bool) (u : V2) :
    dot2 (normal L j) (place L j u) =
      (u.1-reach L j)*gain L j + u.2 - reach L j*World.key L j := by
  cases j <;> simp [normal,place,World.chart,World.mirror,signX,dot2] <;> ring

theorem stop_score (big : 40000 ≤ L) (j : Bool) (m : ℕ) (a : ℕ → Turn) :
    dot2 (normal L j) (move m L j a (m+2) World.stop) - base j =
      level (reach L j) (gain L j) (base j) (base j) (World.key L j) (a (m+2)) 1 0 := by
  rw [move,Function.comp_apply,score_place]
  norm_num [draw,show m+3-(m+2)=1 by omega,push,step,forward,anchor,Turn.act,World.stop,signX,
    level,corner]
  linarith only [target big j]

theorem ready_stop {ε : ℝ} (h : Ready m L ε a) (big : 40000 ≤ L) (j : Bool) :
    dot2 (normal L j) (move m L j a (m+2) World.stop) < base j := by
  rw [← sub_neg,stop_score big]
  obtain ⟨δ,p,u⟩ := h.turns
  have w := u straight ⟨by norm_num [straight],by simpa [straight] using p⟩
  cases j
  · exact w.1
  simpa [reach,gain,base,World.key,straight] using w.2

theorem other_score (big : 40000 ≤ L) (j : Bool) {u : V2}
    (x : u.1 < 3) (y : u.2 ≤ 599/250) :
    dot2 (normal L j) (place L j u) < base j := by
  rw [score_place]
  obtain ⟨p,b⟩ := tilt big j
  linarith only [target big j,mul_lt_mul_of_pos_right x p,y,b,(key_bounds big j).2]

theorem SmallPath.ceiling (p : SmallPath f) (big : 40000 ≤ L) (j : Bool)
    (hi : i ≤ m+2) (h : ∀ᶠ t : ℝ in 𝓝[>] 0, Ready m L t (f t)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ points m L j (f t) i, dot2 (normal L j) z < base j := by
  obtain ⟨v,b⟩ := key_bounds big j
  have s : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ row (World.key L j) m i,
      dot2 (normal L j) (move m L j (f t) i x) < base j := by
    refine (row_finite _ _ _).eventually_all.mpr fun x hx => ?_
    rcases (band v b hi hx).2.2 with ⟨rfl,rfl⟩|y
    · exact h.mono fun _ d => ready_stop d big j
    have cont : Continuous (dot2 (normal L j) ∘ place L j) :=
      (show Continuous (dot2 (normal L j)) by unfold dot2; fun_prop).comp
        (StrictTree.move_continuous (place_rigid L j))
    exact (cont.continuousAt.tendsto.comp (p.limit (World.key L j) m i (m+3-i) x)).eventually
      (gt_mem_nhds (other_score big j (x_span v b hi hx).2 y))
  filter_upwards [s] with t q
  rw [points,live hi]
  rintro _ ⟨x,hx,rfl⟩
  exact q _ hx

end VertexDecision.Ten.Opening

import VertexDecision.BlockSeparation

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Filter _root_.Topology Plates

variable {U K R : Type} (A : Pins U K R)

def grid := A.plates.subdivision A.visible

theorem corner_touch {u : U} {b : A.Bottom} (h : A.plates.uses u b) :
    A.grid.Touch (.inl u) (.inr b) := by
  obtain ⟨y,rfl,rfl⟩ := h
  let x := A.along.symm y
  exact ⟨(x,4),(x,5),congrArg Sum.inl (A.plates.previous y),
    congrArg Sum.inr (congrArg A.point (A.along.apply_symm_apply y)),rfl,rfl⟩

variable {A} {X : A.Bottom → V2}

theorem inset_score {a b p n : V2} {c : ℝ}
    (h : Cell.Along a b p)
    (s : 0 ≤ dot2 n a - c) (t : 0 ≤ dot2 n b - c)
    (ne : dot2 n a = c → dot2 n b = c → False) :
    0 < dot2 n p - c := by
  obtain ⟨r,k,l,rfl⟩ := h
  have e : dot2 n (a + r • (b-a)) - c =
      (1-r) * (dot2 n a - c) + r * (dot2 n b - c) := by simp [dot2]; ring
  rw [e]
  by_cases u : dot2 n a = c
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr l.le) s)
      (mul_pos k (lt_of_le_of_ne t (fun e => ne u (sub_eq_zero.mp e.symm))))
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr l)
      (lt_of_le_of_ne s (fun e => u (sub_eq_zero.mp e.symm)))) (mul_nonneg k.le t)

theorem press (n : V2) (c : ℝ) (u v : U) (ne : u ≠ v)
    (h : ∀ b, A.plates.uses u b → 0 ≤ dot2 n (X b) - c ∧
      (dot2 n (X b) = c → A.plates.uses v b))
    (z : Token R) (q : A.grid.block z = .inl u) (t : ℝ)
    (k : ∀ x, Cell.Along (A.site X x) (A.site X (A.along x)) (A.lowAt X t (x,0)) ∧
              Cell.Along (A.site X x) (A.site X (A.along x)) (A.lowAt X t (x,1))) :
    0 < dot2 n (A.grid.Located (A.lowAt X t) z) - c := by
  obtain ⟨x,rfl,choice⟩ := A.low_start _ _ q
  have h₁ := A.plates.seen x
  have h₂ := A.plates.next_use x
  apply inset_score _ (h _ h₁).1 (h _ h₂).1
  · exact fun a b => A.plates.side_ne x (A.plates.proper _ _ _ _ ne
      h₂ ((h _ h₂).2 b) h₁ ((h _ h₁).2 a))
  · rcases choice with rfl|rfl
    · exact (k x).1
    · exact (k x).2

variable (G : A.Drawing X)
namespace Drawing

variable [Fintype R]
include G

theorem approaches : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x,
    Cell.Along (A.site X x) (A.site X (A.along x)) (A.lowAt X t (x,0)) ∧
    Cell.Along (A.site X x) (A.site X (A.along x)) (A.lowAt X t (x,1)) := by
  apply eventually_all.mpr
  intro x
  filter_upwards [Compass.approach (G.apart x),Compass.approach (G.apart x).symm] with t k p
  rw [A.low_zero,A.low_one]
  exact ⟨k,p.reverse⟩

theorem blocks_apart (u v : U) (ne : u ≠ v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, A.grid.Away (A.lowAt X t) (.inl u) (.inl v) := by
  obtain ⟨n,c,l,r⟩ := G.separate _ _ ne
  filter_upwards [G.approaches] with t k
  have cut (a : V2) : dot2 (-n) a - -c = -(dot2 n a - c) := by simp [dot2]; ring
  have opp : ∀ b, A.plates.uses v b → 0 ≤ dot2 (-n) (X b) - -c ∧
      (dot2 (-n) (X b) = -c → A.plates.uses u b) := by
    intro b h
    rw [cut]
    exact ⟨neg_nonneg.mpr (r b h).1,fun e => (r b h).2 (by
      have m := cut (X b)
      rw [e] at m
      linarith)⟩
  refine ⟨n,c,fun z h => press n c u v ne l z h t k,?_⟩
  intro z h
  have a := press (-n) (-c) v u ne.symm opp z h t k
  rw [cut] at a
  exact neg_pos.mp a

omit G [Fintype R] in
theorem dot_cont (n : V2) (z : Token R) :
    Continuous (fun t => dot2 n (A.grid.Located (A.lowAt X t) z)) := by
  unfold dot2 Blocks.Located grid lowAt
  fun_prop

theorem ring_apart (u : U) (b : A.Bottom) (ne : ¬ A.plates.uses u b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, A.grid.Away (A.lowAt X t) (.inl u) (.inr b) := by
  obtain ⟨x,rfl⟩ := A.point_onto b
  have diff : u ≠ A.owner x := fun e => ne (e.symm ▸ A.plates.seen x)
  obtain ⟨n,c,l,r⟩ := G.separate _ _ diff
  have q := r (A.point x) (A.plates.seen x)
  have p : dot2 n (X (A.point x)) < c := lt_of_le_of_ne (sub_nonpos.mp q.1) (fun e => ne (q.2 e))
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ z, A.grid.block z = .inr (A.point x) →
      dot2 n (A.grid.Located (A.lowAt X t) z) - c < 0 := by
    refine eventually_all.mpr fun z => ?_
    by_cases h : A.grid.block z = .inr (A.point x)
    · have e : A.grid.Located (A.lowAt X 0) z = X (A.point x) := by
        change A.lowAt X 0 (A.plates.low z) = _
        simp [lowAt,A.low_center z _ h]
      have y := (dot_cont (X := X) n z).continuousAt.eventually (gt_mem_nhds
        (show dot2 n (A.grid.Located (A.lowAt X 0) z) < c by rwa [e]))
      exact y.mono fun _ a _ => sub_neg.mpr a
    · exact Eventually.of_forall fun _ e => (h e).elim
  filter_upwards [G.approaches,small.filter_mono nhdsWithin_le_nhds] with t a k
  exact ⟨n,c,fun z h => press n c _ _ diff l z h t a,k⟩

theorem rings_apart (b d : A.Bottom) (ne : b ≠ d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, A.grid.Away (A.lowAt X t) (.inr b) (.inr d) := by
  let n := X b - X d
  let c := (dot2 n (X b) + dot2 n (X d))/2
  have gap : 0 < dot2 n (X b) - dot2 n (X d) := by
    rw [show dot2 n (X b) - dot2 n (X d) = sq2 n by simp [sq2,n,dot2]; ring]
    exact Compass.pos (sub_ne_zero.mpr (G.injective.ne ne))
  have close (x : A.Bottom) (u : V2) (v : ℝ) (p : 0 < dot2 u (X x) - v) :
      ∀ᶠ t : ℝ in 𝓝 0, ∀ z, A.grid.block z = .inr x →
        0 < dot2 u (A.grid.Located (A.lowAt X t) z) - v := by
    refine eventually_all.mpr fun z => ?_
    by_cases h : A.grid.block z = .inr x
    · have e : A.grid.Located (A.lowAt X 0) z = X x := by
        change A.lowAt X 0 (A.plates.low z) = _
        simp [lowAt,A.low_center z _ h]
      have y := (dot_cont (X := X) u z).continuousAt.eventually (lt_mem_nhds
        (show v < dot2 u (A.grid.Located (A.lowAt X 0) z) by rw [e]; exact sub_pos.mp p))
      exact y.mono fun _ a _ => sub_pos.mpr a
    · exact Eventually.of_forall fun _ e => (h e).elim
  have cut (a : V2) : dot2 (-n) a - -c = -(dot2 n a - c) := by simp [dot2]; ring
  have p := close b n c (by unfold c; linarith)
  have q := close d (-n) (-c) (by rw [cut]; unfold c; linarith)
  filter_upwards [(p.and q).filter_mono nhdsWithin_le_nhds] with t h
  refine ⟨n,c,h.1,fun z e => ?_⟩
  have w := h.2 z e
  rw [cut] at w
  exact neg_pos.mp w

theorem clean [Fintype U] : ∀ᶠ t : ℝ in 𝓝[>] 0, A.grid.CleanPlan (A.lowAt X t) := by
  classical
  let : Fintype A.Bottom := Fintype.ofSurjective _ A.point_onto
  apply G.strict.and
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases e : i = j
  · exact Eventually.of_forall fun _ n => (n e).elim
  rcases i with u|b <;> rcases j with v|d
  · exact (G.blocks_apart u v (fun h => e (congrArg _ h))).mono fun _ h _ => .inr h
  · by_cases h : A.plates.uses u d
    · exact Eventually.of_forall fun _ _ => .inl (A.corner_touch h)
    · exact (G.ring_apart u d h).mono fun _ k _ => .inr k
  · by_cases h : A.plates.uses v b
    · exact Eventually.of_forall fun _ _ => .inl (A.corner_touch h).symm
    · exact (G.ring_apart v b h).mono fun _ k _ => .inr k.symm
  · exact (G.rings_apart b d (fun h => e (congrArg _ h))).mono fun _ k _ => .inr k

end Drawing
end VertexDecision.Cap.Pins

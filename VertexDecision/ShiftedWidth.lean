import VertexDecision.StageBounds

namespace VertexDecision.Scan
open Cap Cap.Pins Tilt DiskSection.Alg

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] [DecidableEq U] [DecidableEq K]
    (A : Pins U K R) (k : K ≃ Fin (Fintype.card K)) (M : R → P2) (F : U → P2)
    (d : ℚ) (B : ℕ)

structure Prefixes : Prop where
  localPoints : ∀ i u,
    let t := planQ d (F u) (M i)
    max t.1.peak (max t.2.1.peak t.2.2.peak) ≤ 2^B
  sums : ∀ i (J : Finset K),
    let x := ∑ l ∈ J, (jumpClock A (order k) M F d i l).1
    SmallRat3 B (real3 x) ∧ SmallRat3 B (real3 (output (planQ d (F (A.owner i)) (M i))+x))

variable {A M F d} {task : Prop} {n b m : ℕ} {C : R → P2} {w : U → ℝ}

theorem projection_widths (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (h : SmallRat (parameterBits (fixedBits n b) b) (d:ℝ)) :
    Prefixes A k M F d (roofBitsAt n b) := by
  let l := parameterBits (fixedBits n b) b
  let a := frameBits n (Fintype.card R) (Fintype.card U)
  let u := inputBits n (fixedBits n b) b
  have t := A.graph.tree_card (A.owner A.root) A.tree
  have g := treeBits_mono (n:=n) (r:=Fintype.card R) (r':=45*b) (u:=Fintype.card U)
    (u':=4*b) (e:=Fintype.card K) (e':=4*b) (by omega) (by omega) (by omega) l
  have j : layoutBits l a n (Fintype.card K) ≤ u := by
    refine le_trans (b := treeBits n (Fintype.card R) (Fintype.card U) (Fintype.card K) l) ?_ (g.trans ?_)
    · unfold treeBits placeBits
      dsimp only [a]
      omega
    · dsimp only [u,inputBits,Parameters.roofBits,fieldBits,l]
      omega
  have c : 200*(u+16) ≤ roofBitsAt n b := Nat.mul_le_mul_right _ (by decide : 200 ≤ 833)
  have q : u ≤ roofBitsAt n b := by omega
  constructor
  · intro i v
    have e : l ≤ u ∧ a ≤ u ∧ n ≤ u := by
      unfold layoutBits Tilt.planBits at j
      omega
    have y := planQ_sized (h.mono e.1) ((data.normal v).mono e.2.1)
      ((data.rotated i).mono e.2.2)
    exact Dyadic.widen (y.peak (planQ_le _ _ _)) c
  · intro i J
    obtain ⟨x,y⟩ := project_prefix A (order k) h data.rotated data.normal i J
    have e : (2*Tilt.planBits l a n+2)*Fintype.card K ≤ layoutBits l a n (Fintype.card K) := by
      unfold layoutBits
      omega
    exact ⟨x.mono (e.trans (j.trans q)),y.mono (j.trans q)⟩

theorem sample_prefixes (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    Prefixes A k M F (sampled (precision (fixedBits n b) b) 3) (roofBitsAt n b) := by
  apply projection_widths k data capacity
  rw [sampled_eq,Sampling.real]
  exact Sampling.tick_bits _ (by decide)

end VertexDecision.Scan

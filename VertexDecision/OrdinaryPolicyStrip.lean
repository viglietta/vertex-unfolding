import VertexDecision.OrdinaryPolicyReplay
import VertexDecision.OrdinaryPolicyBinary

noncomputable section
namespace VertexDecision.OrdinaryPolicy
open Cap Trace.Build FrameRecover
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000

theorem linked_encode {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    {A : Pins U K R} {task : Prop} {b n : ℕ} (a : A.Priced task n)
    (c : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    ∃ P : Instance, P.stripBound ∧ P.small b ∧ ETR.CoordBound P.coord (Pins.finalBits n b) ∧
      ∀ i, Models P (policy i) task := by
  classical
  obtain ⟨G,sel,tree,hit,_⟩ := A.strip.generate A.plates.special A.tile_count
  obtain ⟨order,chart,x,cost,p,opens⟩ :=
    Linked.StripBuild.Cap.Pins.Priced.produce_bounded a c sel hit tree
  obtain ⟨h,t⟩ := A.strip_node_bounds sel order chart x p
  have lim : Fintype.card R ≤ 45*b := by omega
  refine ⟨_,h,Pins.size_of_capacity A c sel,
    cost.mono (Pins.coordinateBudget.mono le_rfl lim),?_⟩
  rintro (_|_)
  · exact ordinary h.1 t
  exact ⟨has_frame h.1,fun _ _ k => opens.trans (surface_iff k h.1).symm⟩

theorem both_strip :
    ∃ c : ℕ, ∀ {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V),
      let s := inputLength t
      ∃ P : Instance, P.stripBound ∧
        Fintype.card P.F + Fintype.card P.N ≤ c*s^2 ∧
        ETR.CoordBound P.coord (c*s^44) ∧
        (∀ b, Models P (policy b) (∃ x, t.eval x)) := by
  obtain ⟨n,k⟩ := priced_formula fixed_tiny fixed_exact
  let a := 849289 * area 1
  let b := Pins.finalBits n 1 * area 1 ^ 22
  refine ⟨a+b,?_⟩
  intro V _ _ t s
  obtain ⟨_,_,data⟩ := k t
  obtain ⟨P,q,⟨f,v⟩,m,e⟩ := linked_encode data (count_by_length t)
  have p : 1 ≤ s := Nat.succ_pos _
  refine ⟨P,q,?_,m.mono ((bits_growth n p).trans (Nat.mul_le_mul_right _ (Nat.le_add_left b a))),e⟩
  have g : Fintype.card P.F + Fintype.card P.N ≤ 849289*area s := by
    change Fintype.card P.F + 330489 ≤ 543784*area s at f
    change Fintype.card P.N + 185670 ≤ 305505*area s at v
    omega
  have w := Nat.mul_le_mul_left 849289 (area_growth p)
  rw [← mul_assoc] at w
  exact (g.trans w).trans (Nat.mul_le_mul_right _ (Nat.le_add_right a b))

end VertexDecision.OrdinaryPolicy

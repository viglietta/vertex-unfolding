import VertexDecision.UniversalDecorRims
import VertexDecision.UniversalMount

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {m n : ℕ} {u : ℤ} {h : 0 < u}
    {Q : Fin n → Equation (Fin m)} {d : ℕ}

def reverseBy (flip : Weld D → Bool) : Board F :=
  {D with welds := (List.finRange D.welds.length).map (fun w => (main flip w false,main flip w true))}

theorem length_reverse (flip : Weld D → Bool) :
    (reverseBy flip).welds.length = D.welds.length := by simp [reverseBy]

theorem reverseLimit [Fintype F] (flip : Weld D → Bool) (k l : ℕ) :
    (reverseBy flip).limit k l = D.limit k l := by
  rw [Board.limit,length_reverse]
  rfl

theorem reverse_all (flip : Weld D → Bool) (P : F → F → Prop) :
    (∀ w ∈ (reverseBy flip).welds, P w.1 w.2) ↔
      ∀ w, P (main flip w false) (main flip w true) := by
  constructor
  · intro v w
    exact v _ (List.mem_map_of_mem (f:=fun i => (main flip i false,main flip i true))
      (List.mem_finRange w))
  intro v q hq
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hq
  exact v w

theorem rigid_reverse (flip : Weld D → Bool) (M : F → Motion) :
    (reverseBy flip).rigid M ↔ D.rigid M := by
  let P (i j : F) := (M i).u = (M j).u ∧ (M i).v = (M j).v
  have sym (i j : F) : P i j ↔ P j i := ⟨fun k => ⟨k.1.symm,k.2.symm⟩,fun k => ⟨k.1.symm,k.2.symm⟩⟩
  have alt (w : Weld D) : P (main flip w false) (main flip w true) ↔
      P (D.welds.get w).1 (D.welds.get w).2 := by
    cases g : flip w
    · rw [main,main,g]; simp
    rw [main,main,g]
    simpa using sym (D.welds.get w).2 (D.welds.get w).1
  change (D.layout M ∧ (∀ w ∈ (reverseBy flip).welds, P w.1 w.2)) ↔
    D.layout M ∧ ∀ w ∈ D.welds, P w.1 w.2
  rw [reverse_all]
  apply and_congr_right
  intro _
  constructor
  · intro f w hw
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    exact (alt i).mp (f i)
  intro f w
  exact (alt w).mpr (f _ (List.get_mem _ w))

variable {U K R : Type} {A : Pins U K R} {C : R → V2}
    {k : ℝ} {flip : Weld D → Bool}

theorem extract [Fintype F] {root : F} {b l : ℕ}
    (m : Mount (reverseBy flip) A C k d)
    (small : D.Small l) (arity : ∀ i, (D.corners i).length ≤ b)
    (conn : ∀ i, ReflTransGen D.adj root i) (length : D.limit b l ≤ d+3)
    (paper : A.Paper C) : ∃ Y, D.rigid Y := by
  have len : (reverseBy flip).limit b l ≤ d+3 := by rw [reverseLimit]; exact length
  have sz : (reverseBy flip).Small l := ⟨small.pos,small.points,small.anchors⟩
  obtain ⟨Y,e⟩ := m.extract (root:=root) sz arity conn len paper
  exact ⟨Y,(rigid_reverse flip _).mp e⟩

end VertexDecision.Universal.Decor

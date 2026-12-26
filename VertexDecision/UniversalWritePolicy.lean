import VertexDecision.UniversalWriteStrict
import VertexDecision.VariantScale

noncomputable section
namespace VertexDecision.UniversalWrite
open Flare Branches Retreat Filter _root_.Topology StrictTree Variants ContactOptions

variable {F V : Type} {T : StrictTree.Tree F} {p : V → V3} {u : F → V → Prop}
    {z : F → V → V2} {v : F → V} {d : Frame F V} {s : F → Stage}

def Pin (T : StrictTree.Tree F) (v : F → V) (x : V) (i j : F) : Prop :=
  (i ≠ T.root ∧ T.parent i = j ∧ v i = x) ∨ (j ≠ T.root ∧ T.parent j = i ∧ v j = x)

def Order (T : StrictTree.Tree F) (v : F → V) (d : Frame F V) : Prop :=
  ∀ x i j k l, d.around x i < d.around x j → d.around x j < d.around x k →
    d.around x k < d.around x l → Pin T v x i k → Pin T v x j l → False

variable [Fintype F]

theorem hit_pin (h : Fit p u d true T v Finset.univ z) (extreme : Extreme u z)
    {x : V} {i : F} (hi : i ≠ T.root) (l : Link u z i (T.parent i) x) :
    v i = x := by
  obtain ⟨a,b,c⟩ := l
  have mem : z i x ∈ shape u z i ∩ shape u z (T.parent i) :=
    ⟨subset_convexHull ℝ _ ⟨x,a,rfl⟩,subset_convexHull ℝ _ ⟨x,b,c.symm⟩⟩
  rw [h.opened i (Finset.mem_univ _) hi,Set.mem_singleton_iff] at mem
  by_contra ne
  exact (extreme i _ (h.meet i hi).1).2 (subset_convexHull ℝ _ ⟨x,⟨a,Ne.symm ne⟩,mem⟩)

theorem only_pins (h : Fit p u d true T v Finset.univ z) (extreme : Extreme u z)
    {x : V} {i j : F} (ne : i ≠ j) (l : Link u z i j x) :
    Pin T v x i j := by
  have adj := ((exact_iff_both _).mp h.full).2 i j ne |>.mpr (contact_meets ⟨_,l⟩)
  rcases adj with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact .inl ⟨a,rfl,hit_pin h extreme a l⟩
  exact .inr ⟨a,rfl,hit_pin h extreme a ⟨l.2.1,l.1,l.2.2.symm⟩⟩

theorem Order.correct (order : Order T v d) (h : Fit p u d true T v Finset.univ z)
    (extreme : Extreme u z) : OnSurface d (contacts u z) := by
  intro x i j k l a b c one two
  have ik : i ≠ k := fun e => (a.trans b).ne (congrArg (d.around x) e)
  have jl : j ≠ l := fun e => (b.trans c).ne (congrArg (d.around x) e)
  exact (order x i j k l a b c (only_pins h extreme ik one) (only_pins h extreme jl two)).elim

variable [Fintype V]

theorem Ready.solve (r : Ready p u d T v s z) (order : Order T v d)
    (inj : Function.Injective p) {Ω : Set (F → V → V2)} (op : IsOpen Ω) (hz : z ∈ Ω) :
    ∃ D : Development (FaceOn p u), D.connected ∧ placed p u D ∈ Ω ∧
      Exact u (placed p u D) T ∧ ∀ policy, Accept policy d u (placed p u D) := by
  obtain ⟨a,_,_,_,w⟩ := r.strict 0 (L:=40000) (ε:=1) le_rfl zero_lt_one
  have c : ContinuousAt (adjust s z) 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr (adjust_cont s z i)
  have n : ∀ᶠ t : ℝ in 𝓝[>] 0, adjust s z t ∈ Ω :=
    nhdsWithin_le_nhds (c.preimage_mem_nhds (op.mem_nhds (by rw [adjust_zero]; exact hz)))
  obtain ⟨t,⟨g,h⟩,nearby⟩ := (w.and n).exists
  obtain ⟨D,conn,matchAt⟩ := ETR.Hinge.witness inj (conditions_of_exact h.rigid h.full)
  refine ⟨D,conn,?_⟩
  rw [show placed p u D = adjust s z t from funext fun i => funext (matchAt i)]
  exact ⟨nearby,h.full,strongest_all h.full (contact_groups h.rigid h.full) (h.sign rfl)
    (order.correct h (extreme_pose r.extreme g))⟩

theorem Ready.unfolds (r : Ready p u d T v s z) (order : Order T v d)
    (inj : Function.Injective p) (b : Policy) : Unfolds b d p u := by
  obtain ⟨D,c,_,_,all⟩ := r.solve order inj isOpen_univ (Set.mem_univ _)
  exact ⟨D,c,all b⟩

end VertexDecision.UniversalWrite

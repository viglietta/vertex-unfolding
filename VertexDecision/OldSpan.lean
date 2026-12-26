import VertexDecision.DistinctMark

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open VertexDecision.Transverse
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

def refSlot (S : A.Design sel) (h ν : ℝ) (D : A.Parameters)
    (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3) :=
  slotPlan (D.lifted X pos h 0 0) (D.dips X pos S h ν 0 0)

structure DistinctOld (S : A.Design sel) (h ν : ℝ) (D : A.Parameters)
    (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3) : Prop where
  slots : ∀ b p, Function.Injective (fun i => (D.refSlot S h ν X pos b p i).1)
  hubs : Function.Injective (fun s => (D.centers X pos S ν 0 s).1)
  base : ∀ s i, (D.centers X pos S ν 0 s).1 ≠ (D.low X pos 0 i).1
  gap : ∀ s b p i, (D.centers X pos S ν 0 s).1 ≠ (D.refSlot S h ν X pos b p i).1
  posts : Function.Injective (fun p : Bool × A.WallIndex × Bool =>
    (D.lifted X pos h 0 0 p.1 p.2.1 p.2.2).1)
  low : ∀ b p i j, (D.lifted X pos h 0 0 b p i).1 ≠ (D.low X pos 0 j).1

theorem Built.hub_unique (g : D.Built X pos δ w ε)
    (f : D.Prepared X pos S) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, Function.Injective (fun s => (D.centers X pos S ν 0 s).1) ∧
      ∀ s i, (D.centers X pos S ν 0 s).1 ≠ (D.low X pos 0 i).1 := by
  let u (ν : ℝ) := D.centers X pos S ν 0
  have l (s) : Tendsto (fun ν => (u ν s).1) (𝓝[>] 0) (𝓝 (S.center s.2).1) := by
    have c : Continuous (fun ν => (u ν s).1) := by
      unfold u centers mini minusCopy
      fun_prop
    simpa [u,centers,mini,minusCopy] using
      (c.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have k : ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ s t, s.2 ≠ t.2 → (u ν s).1 ≠ (u ν t).1 := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun t => ?_
    by_cases e : s.2 ≠ t.2
    · exact (keep_gap (l s) (l t) (f.centers.generic.ne e)).mono fun _ x _ => x
    exact Eventually.of_forall fun _ h => (e h).elim
  have b : ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ s i, (u ν s).1 ≠ (D.low X pos 0 i).1 :=
    eventually_all.mpr fun s => eventually_all.mpr fun i => (l s).eventually_ne (f.centers.gap _ i)
  filter_upwards [k,b,self_mem_nhdsWithin] with ν m n p
  refine ⟨?_,n⟩
  intro s t e
  have h : s.2 = t.2 := by_contra fun j => m s t j e
  change (u ν s).1 = (u ν t).1 at e
  simp only [u,centers,mini,minusCopy,atLow,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,
    smul_eq_mul,h] at e
  have j := g.unique 0 (sub_right_inj.mp (mul_left_cancel₀ (ne_of_gt p) (add_left_cancel e)))
  obtain ⟨i,c⟩ := s
  obtain ⟨l,d⟩ := t
  change c = d at h
  subst d
  have s : prev (i,c) = prev (l,c) := Prod.ext (A.plan.corners c j) rfl
  simpa using congrArg Cap.turn s

theorem refSlot_base (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (S : A.Design sel) (b : Bool) (p : A.WallIndex) (i : Fin 3) :
    D.refSlot S 0 0 X pos b p i = D.low X pos 0 (shaft A b p) := by
  have t := D.reference_slot X pos S b p i
  rw [bankSlot,reference,realPoint,D.peakRef] at t
  cases b <;> exact t

theorem refSlot_limit {I : Type} {F : Filter I} {h' ν' : I → ℝ}
    (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3) (S : A.Design sel)
    (t : Tendsto h' F (𝓝 h)) (v : Tendsto ν' F (𝓝 ν)) (b : Bool) (p : A.WallIndex) (i : Fin 3) :
    Tendsto (fun j => (D.refSlot S (h' j) (ν' j) X pos b p i).1)
      F (𝓝 (D.refSlot S h ν X pos b p i).1) := by
  have l := (D.reference_vary S X pos 0 t v (tendsto_const_nhds (x := 0)) (bankSlot b p) i).fst_nhds
  cases b <;> exact l

theorem refSlot_inj (ne : (D.lifted X pos h 0 0 b p false).1 ≠ (D.lifted X pos h 0 0 b p true).1)
    (S : A.Design sel) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, Function.Injective (fun i => (D.refSlot S h ν X pos b p i).1) := by
  have m : (D.refSlot S h 0 X pos b p 1).1 =
      ((D.lifted X pos h 0 0 b p false).1 + (D.lifted X pos h 0 0 b p true).1)/2 := by
    simp [refSlot,slotPlan,dips,wedgePoint]
    ring
  have a : (D.lifted X pos h 0 0 b p false).1 ≠ (D.refSlot S h 0 X pos b p 1).1 :=
    fun e => ne (by linarith only [e,m])
  have z : (D.refSlot S h 0 X pos b p 1).1 ≠ (D.lifted X pos h 0 0 b p true).1 :=
    fun e => ne (by linarith only [e,m])
  have k := refSlot_limit D X pos S (tendsto_const_nhds (x := h)) from_right b p 1
  filter_upwards [k.eventually_ne a.symm,k.eventually_ne z] with ν i l
  exact Blueprint.triple _ i.symm ne l


end VertexDecision.Cap.Pins.Parameters

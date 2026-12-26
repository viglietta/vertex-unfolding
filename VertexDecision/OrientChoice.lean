import VertexDecision.LongSide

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

variable {x : A.Tile → V2} {η : ℝ}

def suitable (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (S : A.Design sel) (h ν : ℝ) (order : Ordinary A.WallIndex sel → Bool) :=
  ∀ c, let t := A.plan.arranged A.plates.special sel order c
    let u := D.baseline X pos S h ν
    Distant (u (.inr t.a)) (u (.inr t.b)) (u t.c)

theorem DistinctOld.adapt (a : D.DistinctOld S h ν X pos) :
    ∃ o, D.suitable X pos S h ν o := by
  let u := D.baseline X pos S h ν
  let o (c : Ordinary A.WallIndex sel) :=
    let t := A.plan.roof A.plates.special c.val
    decide (|u (.inr t.a)-u t.c| < |u (.inr t.b)-u t.c|)
  refine ⟨o,?_⟩
  intro c
  let t := A.plan.roof A.plates.special c.val
  have m : u (.inr t.a) ≠ u (.inr t.b) := a.first_pair c.val
  by_cases e : |u (.inr t.a)-u t.c| < |u (.inr t.b)-u t.c|
  · have yes : o c = true := decide_eq_true e
    simp only [arranged,yes]
    exact ⟨m.symm,e.le⟩
  have no : o c = false := decide_eq_false e
  simp only [arranged,no]
  exact ⟨m,le_of_not_gt e⟩

theorem suitable.move {T : A.Design sel} {o} (k : D.suitable X pos S h ν o)
    (e : S.center = T.center) (u : T.order = o) : D.suitable X pos T h ν T.order := by
  unfold suitable
  rw [u,← baseline_eq (D := D) (X := X) (pos := pos) (h := h) (ν := ν) e]
  exact k

theorem suitable.long (k : D.suitable X pos S h ν S.order) (c : Ordinary A.WallIndex sel) :
    let f := D.facePlan X pos (fun _ => 1) S h ν 0 0 originLift c
    D.maximumSpan X pos S h ν c.val = |f.A.1 - f.C.1| := by
  let u := D.baseline X pos S h ν
  have e := (k c).2
  let t := A.plan.roof A.plates.special c.val
  change max |u (.inr t.a) - u t.c| |u (.inr t.b) - u t.c| =
    |u (.inr (t.order (S.order c)).a) - u (t.order (S.order c)).c|
  change |u (.inr (t.order (S.order c)).b) - u (t.order (S.order c)).c| ≤
    |u (.inr (t.order (S.order c)).a) - u (t.order (S.order c)).c| at e
  cases eq : S.order c
  · rw [eq] at e
    exact max_eq_left e
  · rw [eq] at e
    exact max_eq_right e

def shapeAt (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (S : A.Design sel) (h ν depth d r : ℝ) (τ : A.Lift sel)
    (c : Ordinary A.WallIndex sel) :=
  (D.facePlan X pos δ S h ν d r τ c).tip (S.patch c).rates depth r

theorem suitable.parallel (a : D.suitable X pos S h ν S.order) (m : D.DistinctMark S h ν X pos)
    (b : ∀ i, h < η * D.maximumSpan X pos S h ν i) (hp : 0 < h) (p : 0 < η)
    (g : D.Built X pos δ w ε) (τ : A.Lift sel) (c : Ordinary A.WallIndex sel) :
    Parallel (D.shapeAt X pos δ S h ν 0 0 0 τ c) η := by
  unfold shapeAt
  rw [D.plan_scale_zero,g.family.limit,Blueprint.core_edges]
  let f := D.facePlan X pos (fun _ => 1) S h ν 0 0 originLift c
  have H := D.plan_high X pos (fun _ => 1) S h ν 0 originLift c
  have z : Endmost f := Pattern.endmost (S.patch c) _ _ (a c)
  refine Blueprint.first_edges f H p z ?_ (m.marks c)
  have w := b c.val
  rw [a.long c] at w
  have level : f.C.2.2 = D.H ∨ f.C.2.2 = D.H + h := by
    let t := A.plan.arranged A.plates.special sel S.order c
    change (D.platform X pos (fun _ => 1) S h ν 0 0 t.c).2.2 = D.H ∨
      (D.platform X pos (fun _ => 1) S h ν 0 0 t.c).2.2 = D.H + h
    cases t.c with
    | inl i => exact .inl rfl
    | inr i => exact .inr (D.ceiling_zero h i)
  have e : f.A.2.2 = D.H+h := H.a
  rw [e]
  rcases level with l|l
  · rw [l,add_sub_cancel_left,abs_of_pos hp];exact w
  rw [l,sub_self,abs_zero]
  exact hp.trans w

theorem Built.prepare_parallel (g : D.Built X pos δ w ε)
    (plan : (Ordinary A.WallIndex sel → Bool) → A.Design sel)
    (ok : ∀ o, (plan o).center = x ∧ (plan o).order = o ∧ D.Prepared X pos (plan o))
    (p : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∃ o, ∀ τ c,
      Parallel (D.shapeAt X pos δ (plan o) h ν 0 0 0 τ c) η := by
  let z : Ordinary A.WallIndex sel → Bool := fun _ => false
  have a : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ o, ∀ᶠ ν : ℝ in 𝓝[>] 0, D.DistinctMark (plan o) h ν X pos :=
    eventually_all.mpr fun o => (ok o).2.2.mark_clear
  have b : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ o, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ i,
      h < η * D.maximumSpan X pos (plan o) h ν i :=
    eventually_all.mpr fun o => (ok o).2.2.span_wide p
  filter_upwards [a,b,(ok z).2.2.old_clear g,self_mem_nhdsWithin] with h m l k hp
  filter_upwards [eventually_all.mpr m,eventually_all.mpr l,k] with ν u v d
  obtain ⟨o,t⟩ := d.adapt
  have t' := t.move ((ok z).1.trans (ok o).1.symm) (ok o).2.1
  exact ⟨o,t'.parallel (u o) (v o) hp p g⟩


end VertexDecision.Cap.Pins.Parameters

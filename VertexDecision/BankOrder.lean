import VertexDecision.SpacingLimit
import VertexDecision.SlotGeneric

noncomputable section
namespace VertexDecision.Transverse
open Flare Filter _root_.Topology

def level (k : ℝ) (p : V2) := k*p.1+p.2

def PerRim (E : Type) := E → Fin 3 → V2

variable {E J : Type} {k : ℝ} {p q : V2} {u : PerRim E}

def Before (k : ℝ) (x y : Fin 3 → V2) :=
  ∀ i j, level k (x i) < level k (y j)

def Sorted (k : ℝ) (u : PerRim E) :=
  ∀ a b, a ≠ b → Before k (u a) (u b) ∨ Before k (u b) (u a)

theorem level_ne (a : p.1 ≠ q.1) : ∀ᶠ k : ℝ in 𝓝[>] 0, level k p ≠ level k q := by
  simpa [level,mul_comm,add_comm] using
    (Cap.WallLine.perturbed (x := p.2) (y := q.2) a)

theorem move_level {μ : Filter J} {f : J → V2} (k : ℝ)
    (t : Tendsto f μ (𝓝 p)) : Tendsto (fun j => level k (f j)) μ (𝓝 (level k p)) :=
  (t.fst_nhds.const_mul k).add t.snd_nhds

theorem Before.keep {μ : Filter J} {x y : Fin 3 → V2} (a : Before k x y)
    (f g : J → Fin 3 → V2) (l : ∀ i, Tendsto (fun j => f j i) μ (𝓝 (x i)))
    (r : ∀ i, Tendsto (fun j => g j i) μ (𝓝 (y i))) :
    ∀ᶠ j in μ, Before k (f j) (g j) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (move_level k (l i)).eventually_lt (move_level k (r j)) (a i j)

theorem Sorted.keep [Finite E] {μ : Filter J} (a : Sorted k u) (v : J → PerRim E)
    (c : ∀ i j, Tendsto (fun x => v x i j) μ (𝓝 (u i j))) :
    ∀ᶠ x in μ, Sorted k (v x) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases n : i = j
  · exact Eventually.of_forall fun _ e => (e n).elim
  rcases a i j n with t|t
  · exact (t.keep (fun x => v x i) (fun x => v x j) (c i) (c j)).mono fun _ h _ => .inl h
  · exact (t.keep (fun x => v x j) (fun x => v x i) (c j) (c i)).mono fun _ h _ => .inr h

def Pair (f g : ℝ → Fin 3 → V2) : Prop :=
  ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
    Before k (f h) (g h) ∨ Before k (g h) (f h)

theorem apart {f g : ℝ → Fin 3 → V2} (a : p.1 ≠ q.1)
    (l : ∀ i, Tendsto (fun h => f h i) (𝓝[>] 0) (𝓝 p))
    (r : ∀ i, Tendsto (fun h => g h i) (𝓝[>] 0) (𝓝 q)) : Pair f g := by
  filter_upwards [level_ne a] with k n
  rcases lt_or_gt_of_ne n with t|t
  · have z : Before k (fun _ => p) (fun _ => q) := fun _ _ => t
    exact (z.keep f g l r).mono fun _ h => .inl h
  · have z : Before k (fun _ => q) (fun _ => p) := fun _ _ => t
    exact (z.keep g f r l).mono fun _ h => .inr h

def Drift (f : ℝ → Fin 3 → V2) (a v : V2) :=
  ∀ i, ∃ t, ∀ h, f h i = a + h • v + h^2 • t

theorem Drift.tends {f : ℝ → Fin 3 → V2} {a v : V2} (l : Drift f a v) (i : Fin 3) :
    Tendsto (fun h => f h i) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨z,e⟩ := l i
  have t : Continuous (fun h : ℝ => a + h • v + h^2 • z) := by fun_prop
  simp only [e]
  simpa using (t.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

theorem Drift.first {f g : ℝ → Fin 3 → V2} {a v w : V2}
    (l : Drift f a v) (r : Drift g a w) (e : level k v < level k w) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Before k (f h) (g h) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  obtain ⟨b,hb⟩ := l i
  obtain ⟨c,hc⟩ := r j
  have h : ∀ᶠ t : ℝ in 𝓝 0, level k v+t*level k b < level k w+t*level k c := by
    have t (x y : ℝ) : Continuous (fun i => x+i*y) := by fun_prop
    exact (t _ _).continuousAt.eventually_lt (t _ _).continuousAt (by simpa using e)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t j u
  rw [hb,hc]
  have m := mul_lt_mul_of_pos_left j (show 0 < t from u)
  simp only [level,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at m ⊢
  linarith

theorem Drift.distinct {f g : ℝ → Fin 3 → V2} {a b v w : V2}
    (l : Drift f a v) (r : Drift g b w) (eq : a.1 = b.1 → a = b) (n : v.1 ≠ w.1) : Pair f g := by
  by_cases e : a.1 = b.1
  · obtain rfl := eq e
    filter_upwards [level_ne n] with k ne
    rcases lt_or_gt_of_ne ne with t|t
    · exact (l.first r t).mono fun _ h => .inl h
    · exact (r.first l t).mono fun _ h => .inr h
  exact apart e l.tends r.tends

theorem choose_direction [Finite E] (f : ℝ → PerRim E)
    (p : ∀ i j, i ≠ j → Pair (fun h => f h i) (fun h => f h j)) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0, Sorted k (f h) := by
  have t : ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → ∀ᶠ h : ℝ in 𝓝[>] 0,
      Before k (f h i) (f h j) ∨ Before k (f h j) (f h i) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    exact (p i j e).mono fun _ h _ => h
  filter_upwards [t] with k m
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases e : i = j
  · exact Eventually.of_forall fun _ h => (h e).elim
  exact (m i j e).mono fun _ h _ => h

end VertexDecision.Transverse

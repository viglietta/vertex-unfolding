import VertexDecision.Hubs
import VertexDecision.BlockFans

noncomputable section
namespace VertexDecision.Slice
open Flare Flare.Plane
open Cell

variable {I : Type} {Y : I → V2} {P Q : Set I}

theorem Meet.refl (Y : I → V2) (P : Set I) : Meet Y P P := by
  intro x h _
  rwa [Set.inter_self]

theorem Meet.symm (h : Meet Y P Q) : Meet Y Q P := by
  intro x b a
  rw [Set.inter_comm]
  exact h x a b

def Beyond (Y : I → V2) (a b : I) (P : Set I) (u : I) :=
  0 < turn (Y a) (Y b) (Y u) ∨ turn (Y a) (Y b) (Y u) = 0 ∧ u ∈ P

theorem across {a b x y z u v w : I}
    (p : turn (Y a) (Y b) (Y x) ≤ 0) (q : turn (Y a) (Y b) (Y y) ≤ 0)
    (r : turn (Y a) (Y b) (Y z) ≤ 0)
    (h : Beyond Y a b {x,y,z} u) (i : Beyond Y a b {x,y,z} v)
    (j : Beyond Y a b {x,y,z} w) : Meet Y {x,y,z} {u,v,w} := by
  intro t first second
  have l : 0 ≤ -turn (Y a) (Y b) t := by
    apply (high _ (neg (through _ _)) _ Set.univ _ first).1
    rintro _ ⟨k,e,rfl⟩
    refine ⟨neg_nonneg.mpr ?_,fun _ => Set.mem_univ _⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases e with rfl|rfl|rfl <;> assumption
  have side (k : I) (e : k ∈ ({u,v,w} : Set I)) : Beyond Y a b {x,y,z} k := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases e with rfl|rfl|rfl <;> assumption
  have g : 0 ≤ turn (Y a) (Y b) t ∧ (turn (Y a) (Y b) t = 0 →
      t ∈ convexHull ℝ (Y '' (({x,y,z} : Set I) ∩ {u,v,w}))) := by
    apply high _ (through _ _) _ _ _ second
    rintro _ ⟨k,e,rfl⟩
    rcases side k e with pos|⟨z₀,mem⟩
    · exact ⟨pos.le,fun eq => (pos.ne' eq).elim⟩
    · exact ⟨z₀.ge,fun _ => ⟨k,⟨mem,e⟩,rfl⟩⟩
  exact g.2 (le_antisymm (neg_nonneg.mp l) g.1)

end VertexDecision.Slice

namespace VertexDecision.Cap.Outline
open Flare Flare.Plane Slice Filter _root_.Topology

variable {V T P : Type} (L : Outline V T P) (low : V → V2) (h : Side T → V2)

abbrev Atom (V T : Type) := V ⊕ Side T

def footAtom (s : Side T) : Atom V T := .inl (L.base s)
def highAtom (V : Type) (s : Side T) : Atom V T := .inr s
def lay : Atom V T → V2 := Sum.elim low h

def arm (s : Side T) : Set (Atom V T) := {L.footAtom s,L.footAtom (turn s),highAtom V s}
def wedge (s : Side T) : Set (Atom V T) := {L.footAtom s,highAtom V s,highAtom V (prev s)}
def eye (V : Type) (s : Side T) : Set (Atom V T) := {highAtom V s,highAtom V (turn s),highAtom V (prev s)}

theorem twice (s : Side T) : turn (turn s) = prev s :=
  Prod.ext ((by decide : ∀ i : Fin 3, i + 1 + 1 = i + 2) s.1) rfl
theorem twiceBack (s : Side T) : prev (prev s) = turn s :=
  Prod.ext ((by decide : ∀ i : Fin 3, i + 2 + 2 = i + 1) s.1) rfl

structure RingPlan : Prop extends L.Hubs low h where
  away : ∀ s, 0 < Cell.turn (L.atLow low s) (h s) (h (turn s))
  endpos : ∀ s, 0 < Cell.turn (L.atLow low (prev s)) (h s) (h (turn s))

variable {L low h}

private theorem parallel {a c u v : V2} {d : ℝ}
    (p : 0 < Cell.turn u c a) (r : v-u = d • (c-a)) (hd : 0 < d) :
    0 < Cell.turn a u v ∧ 0 < Cell.turn c u v := by
  have k := sub_eq_iff_eq_add.mp r
  rw [k]
  have e : Cell.turn a u (d • (c-a) + u) = d*Cell.turn u c a := by
    simp [Cell.turn,det]; ring
  have g : Cell.turn c u (d • (c-a) + u) = d*Cell.turn u c a := by
    simp [Cell.turn,det]; ring
  rw [e,g]
  exact ⟨mul_pos hd p,mul_pos hd p⟩

theorem ring_opening [Finite T] {x : T → V2} (central : ∀ s, L.Central low s (x s.2)) :
    ∀ᶠ d in 𝓝 (0:ℝ), 0 < d → L.RingPlan low (L.mini low x d) := by
  filter_upwards [opening central] with d p hd
  have k := p hd
  have test (s) := parallel (k.inner s).2.2.1 (v := L.mini low x d (turn s)) (d := d)
    (by
      unfold mini
      rw [prev_turn]
      change minusCopy _ (x s.2) _ - minusCopy _ (x s.2) _ = _
      ext <;> simp [minusCopy] <;> ring) hd
  exact ⟨k,fun s => (test s).1,fun s => (test s).2⟩

theorem RingPlan.stable [Finite T] {h : ℝ → Side T → V2} {p : ℝ → V → V2}
    (pos : L.RingPlan (p 0) (h 0))
    (hp : ∀ v, Continuous (fun d => p d v)) (hc : ∀ i, Continuous (fun d => h d i)) :
    ∀ᶠ d in 𝓝 (0:ℝ), L.RingPlan (p d) (h d) := by
  have h1 : ∀ᶠ d in 𝓝 (0:ℝ), ∀ s, 0 < Cell.turn (L.atLow (p d) s) (h d s) (h d (turn s)) := by
    refine eventually_all.mpr fun s => Cell.keep_pos ?_ (pos.away s)
    unfold Cell.turn det atLow
    fun_prop
  have h2 : ∀ᶠ d in 𝓝 (0:ℝ), ∀ s, 0 < Cell.turn (L.atLow (p d) (prev s))
      (h d s) (h d (turn s)) := by
    refine eventually_all.mpr fun s => Cell.keep_pos ?_ (pos.endpos s)
    unfold Cell.turn det atLow
    fun_prop
  filter_upwards [pos.toHubs.keep hp hc,h1,h2] with d a b c
  exact ⟨a,b,c⟩

theorem ring_generic [Fintype T] {J : Type} [Finite J] {K : Subfield ℝ}
    (pos : L.Oriented low) (q : ∀ i, Cell.Defined K (low i)) (seen : J → ℝ) :
    ∃ h : Side T → V2, (∀ i, Cell.Defined K (h i)) ∧ Function.Injective (fun i => (h i).1) ∧
      (∀ i j, (h i).1 ≠ seen j) ∧ L.RingPlan low h := by
  obtain ⟨x,f,hx⟩ := centers pos q
  obtain ⟨d,hd,m,good⟩ := Cell.choose_small K (ring_opening hx)
  let y := L.mini low x d
  have e (s) : Cell.Defined K (y s) := (f s.2).add (((f s.2).sub (q _)).scale m)
  refine Cell.nudge_generic K y seen e (L.RingPlan low) ?_
  intro r
  exact RingPlan.stable (p := fun _ => low) (h := Cell.nudge y r) (by simpa [y] using good hd)
    (fun _ => continuous_const) (fun i => by unfold Cell.nudge; fun_prop)

end VertexDecision.Cap.Outline

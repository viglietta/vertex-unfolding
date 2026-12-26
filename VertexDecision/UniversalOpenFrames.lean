import VertexDecision.UniversalOpenProfile

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

def step (r : ℝ) (m : ℕ) (a : ℕ → Turn) (i : ℕ) : V2 → V2 :=
  forward (anchor r m i) false (a i)

def push (r : ℝ) (m : ℕ) (a : ℕ → Turn) (i : ℕ) : ℕ → V2 → V2
  | 0 => id
  | k+1 => step r m a (i+k) ∘ push r m a i k

def draw (m : ℕ) (L : ℝ) (j : Bool) (a : ℕ → Turn) (i : ℕ) :=
  push (World.key L j) m a i (m+3-i)

def flat (m : ℕ) (L : ℝ) (j : Bool) (a : ℕ → Turn) (i : ℕ) :=
  convexHull ℝ (draw m L j a i '' raw m L j i)

def zero : ℕ → Turn := fun _ => straight

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn}

theorem step_rigid (r : ℝ) (m : ℕ) (a : ℕ → Turn) (i : ℕ) (x y : V2) :
    sq2 (step r m a i x - step r m a i y) = sq2 (x-y) := by
  let q := anchor r m i
  let u : V2 := (x.1-q.1,q.2-x.2)
  let v : V2 := (y.1-q.1,q.2-y.2)
  have h := (a i).rigid 0 u v
  rw [Turn.move,Turn.move,sub_zero,sub_zero] at h
  change sq2 ((a i).act u - (a i).act v) = _
  rw [h]
  simp [u,v,sq2,dot2]
  ring

theorem push_rigid (r : ℝ) (m : ℕ) (a : ℕ → Turn) (i k : ℕ) (x y : V2) :
    sq2 (push r m a i k x - push r m a i k y) = sq2 (x-y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [push,Function.comp_apply,step_rigid]
    exact ih

theorem draw_rigid (m : ℕ) (L : ℝ) (j : Bool) (a : ℕ → Turn) (i : ℕ) (x y : V2) :
    sq2 (draw m L j a i x - draw m L j a i y) = sq2 (x-y) :=
  push_rigid _ _ _ _ _ _ _

theorem push_add (r : ℝ) (m : ℕ) (a : ℕ → Turn) (i k n : ℕ) :
    push r m a i (k+n) = push r m a (i+k) n ∘ push r m a i k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,push,ih,push,← Nat.add_assoc]
    rfl

theorem draw_shift (h : i+k ≤ m+3) :
    draw m L j a i = draw m L j a (i+k) ∘ push (World.key L j) m a i k := by
  unfold draw
  rw [show m+3-i=k+(m+3-(i+k)) by omega,push_add]

theorem draw_pin (h : i ≤ m+2) :
    draw m L j a i (anchor (World.key L j) m i) = draw m L j a (i+1) 0 := by
  rw [draw_shift (k:=1) (by omega : i+1 ≤ m+3)]
  simp [push,step,forward,Turn.act,signX]
  rfl

theorem gap_shift (h : i+k ≤ m+3)
    (clear : Disjoint
      (convexHull ℝ (push (World.key L j) m a i k '' raw m L j i))
      (convexHull ℝ (raw m L j (i+k)))) :
    Disjoint (flat m L j a i) (flat m L j a (i+k)) := by
  rw [flat,flat,draw_shift h,Function.comp_def,← Set.image_image (draw m L j a _) (push (World.key L j) m a i _),StrictTree.move_hull (draw_rigid m L j a (i+k)),
      StrictTree.move_hull (draw_rigid m L j a (i+k))]
  exact Set.disjoint_image_of_injective (StrictTree.move_injective (draw_rigid _ _ _ _ _)) clear

theorem hit_shift (h : i+1 ≤ m+3)
    (contact : convexHull ℝ (step (World.key L j) m a i '' raw m L j i) ∩
      convexHull ℝ (raw m L j (i+1)) = {0}) :
    flat m L j a i ∩ flat m L j a (i+1) = {draw m L j a (i+1) 0} := by
  rw [flat,flat,draw_shift h,Function.comp_def,← Set.image_image (draw m L j a _) (push (World.key L j) m a i _)]
  exact StrictTree.move_inter (draw_rigid m L j a (i+1)) contact

structure SmallPath (a : ℝ → ℕ → Turn) : Prop where
  cos : ∀ i, Tendsto (fun t => (a t i).c) (𝓝[>] 0) (𝓝 1)
  sin : ∀ i, Tendsto (fun t => (a t i).s) (𝓝[>] 0) (𝓝 0)
  pos : ∀ i, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (a t i).s

variable {f : ℝ → ℕ → Turn}

theorem SmallPath.limit (h : SmallPath f) (r : ℝ) (m i k : ℕ) (x : V2) :
    Tendsto (fun t => push r m (f t) i k x) (𝓝[>] 0) (𝓝 (push r m zero i k x)) := by
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    have a := h.cos (i+k)
    have b := h.sin (i+k)
    have u := ih.fst_nhds.sub (tendsto_const_nhds (x:=(anchor r m (i+k)).1))
    have v := (tendsto_const_nhds (x:=(anchor r m (i+k)).2)).sub ih.snd_nhds
    exact ((a.mul u).sub (b.mul v)).prodMk_nhds ((b.mul u).add (a.mul v))

theorem SmallPath.score (h : SmallPath f) (r : ℝ) (m i k : ℕ) (x n : V2) :
    Tendsto (fun t => dot2 n (push r m (f t) i k x)) (𝓝[>] 0)
      (𝓝 (dot2 n (push r m zero i k x))) := by
  have c : Continuous (dot2 n) := by unfold dot2; fun_prop
  exact c.continuousAt.tendsto.comp (h.limit _ _ _ _ _)

theorem push_far (pos : 0 < r) (cap : r ≤ 1/20000) (m i k : ℕ) (x : V2) :
    (push r m zero i k x).1 ≤ x.1 - (k:ℝ)*(2999/1000) := by
  induction k with
  | zero => simp [push]
  | succ k ih =>
    have p := (anchor_base pos cap m (i+k)).1
    simp only [push,Function.comp_apply,step,forward,zero,straight,Turn.act,signX,
      Bool.false_eq_true,ite_false,Nat.cast_succ]
    linarith only [ih,p]

end VertexDecision.Ten.Opening

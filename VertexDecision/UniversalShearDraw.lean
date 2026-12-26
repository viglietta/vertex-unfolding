import VertexDecision.UniversalShearParent

noncomputable section
namespace VertexDecision.Universal.Shear
open Flare Cap Cap.Pins Tilt Scan

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} {P Q : A.Ancestry} {C M : R → P2}
    {n : ℕ} {z : U → ℝ}

variable [Fintype R]

def shift (A : Pins U K R) (M : R → P2) (n : ℕ) (x : R) : ℚ :=
  let h := (Finset.univ.filter fun y => (M x).1 < (M y).1).card
  let q := bound n + 4 + 4*h
  if (M (A.along x)).1 < (M (A.along.symm x)).1 then q else -q

theorem shift_matches (A : Pins U K R) (M : R → P2) (n : ℕ) :
    shift A M n = guide (real2 ∘ M) (vector A (real2 ∘ M)) (bound n) := by
  funext x
  have order : (Finset.univ.filter fun y => (M x).1 < (M y).1) =
      (Finset.univ.filter fun y => ((real2 ∘ M) x).1 < ((real2 ∘ M) y).1) := by
    ext
    simp [real2]
  simp only [shift,guide,Pins.height,taller,order,positive]

variable [Fintype U] [Fintype K] [DecidableEq U]

def output (A : Pins U K R) (k : K ≃ Fin (Fintype.card K)) (M : R → P2) (n : ℕ) (x : U) : P2 :=
  let p := pathInfo A A.root (order k)
  let q := bands (A.owner A.root) (fun y => (p y).2.1)
    (fun y => shift A M n (p y).2.2.2) (margin R (bound n)) (Fintype.card U) x
  (q.1,q.2-1)

theorem draw (k : K ≃ Fin (Fintype.card K)) (root : P.root = A.owner A.root)
    (proto : Prototype P M z) (axis : A.DistinctX (real2 ∘ M))
    (cost : ∀ x, SmallRat2 n (real2 (M x))) :
    let F := output A k M n
    (∀ x, SmallRat2 (frameBits (bits n) (Fintype.card R) (Fintype.card U)) (real2 (F x))) ∧
    A.UprightFamily (A.view M F) (A.solid M F) scale z := by
  obtain ⟨Q,eq,r⟩ := rooted A A.root (order k) (order_all k)
  have a := transfer (root.trans eq.symm) proto
  let Y := real2 ∘ M
  let N := vector A Y
  let L := margin R (bound n)
  have v := directions cost a.faces axis
  have pos : 0 < L := by
    exact_mod_cast (lt_trans (show (0:ℝ) < bound n by
      exact_mod_cast zero_lt_one.trans v.pos) (margin_big (R:=R)))
  let F := Q.frame L pos (guide Y N (bound n))
  have H := directions_at axis a.incoming v pos
  have d : A.Drawing (A.view M (Band.normal ∘ F) 0) :=
    ⟨picture_side F a.faces,H.separate⟩
  have same : output A k M n = Band.normal ∘ F := by
    funext x
    have l : (fun y => (pathInfo A A.root (order k) y).2.1) = Q.prev :=
      funext fun y => congrArg (fun z => z.2.1) (r y).symm
    have t : (fun y => shift A M n (pathInfo A A.root (order k) y).2.2.2) =
        guide Y N (bound n) ∘ Q.port := by
      funext y
      rw [← r,shift_matches]
      rfl
    dsimp only [output]
    rw [← eq,l,t]
    erw [bands_eq Q _ pos _ _ (level_small Q x)]
    rfl
  dsimp only
  rw [same]
  exact ⟨fun i => Q.normal_cost (bound_size n) pos i,
    A.ready_family _ _ _ ⟨d,a.width,a.span⟩
      (fun i => axis i _ (A.stays i).symm (A.plates.next_ne i).symm)⟩

open scoped Classical

theorem raw (k : K ≃ Fin (Fintype.card K)) (root : P.root = A.owner A.root)
    (proto : Prototype P M z) (axis : A.DistinctX (real2 ∘ M))
    (metric : ∀ i j, A.owner i = A.owner j →
      sq2 (real2 (M i)-real2 (M j)) = sq2 (real2 (C i)-real2 (C j)))
    (size : ∀ u, Flags.mass (A.plates.uses u) ≤ 18)
    (orig : ∀ x, SmallRat2 n (real2 (C x))) (rot : ∀ x, SmallRat2 n (real2 (M x)))
    (width : ∀ u, SmallRat n (z u)) {task : Prop} (task_iff : A.Paper (real2 ∘ C) ↔ task) :
    A.RawData task (bits n) C M (output A k M n) z := by
  obtain ⟨normal,up⟩ := draw k root proto axis rot
  refine ⟨size,fun i => (orig i).mono (bits_le _),fun i => (rot i).mono (bits_le _),
    fun i => (width i).mono (bits_le _),normal,up,fun i => (proto.width i).2,?_,task_iff.mp,task_iff.mpr⟩
  intro d x y e
  exact (A.solid_distance _ _ _ _ _ e).trans (metric x y e)

end VertexDecision.Universal.Shear

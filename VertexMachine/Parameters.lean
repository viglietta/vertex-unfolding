import VertexMachine.Iteration
import VertexDecision.LinkBound
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Param
variable {A : Type} {w : A → Word} {n m : A → ℕ} {p q : A → ℚ}

theorem powLen (h : Len w n) (k : ℕ) : Len w fun x => n x ^ k := by
  induction k with
  | zero => exact changeNat (Len.const 1) (by simp)
  | succ k ih => exact changeNat (ih.mul h) fun _ => (pow_succ _ _).symm

theorem subLen (h : Len w n) (e : Len w m) : Len w fun x => n x - m x :=
  (h.drop e).change fun _ => by simp [rep]

theorem constant (q : ℚ) : Qval w fun _ => q := Fast.const _

theorem powQ (h : Qval w p) (k : ℕ) : Qval w fun i => p i ^ k := by
  induction k with
  | zero => exact (constant 1).change fun _ => by simp
  | succ k ih => exact (mulQ ih h).change fun _ => by simp [pow_succ]

theorem inverseQ (h : Qval w p) : Qval w fun i => (p i)⁻¹ :=
  (divQ (constant 1) h).change fun _ => by simp

theorem negQ (h : Qval w p) : Qval w fun i => -(p i) :=
  (subQ (constant 0) h).change fun _ => by simp

theorem castQ (h : Len w n) : Qval w fun i => (n i : ℚ) :=
  (h.call lenW_polyTime |>.call Bridge.Emit.Q.cast_poly).change fun _ => by
    simp only [Bridge.Emit.Q.cast_spec,lenW_value,rep,List.length_replicate]

theorem tolQ (h : Len w n) : Qval w fun i => Dyadic.tol (n i) := by
  refine (h.call Bridge.Emit.Q.dyadic_poly).change fun i => ?_
  rw [Bridge.Emit.Q.dyadic_spec]
  simp [rep,SectionC.DyadicBounds.radius,SectionC.DyadicBounds.power,Dyadic.tol]

theorem twoQ (h : Len w n) : Qval w fun i => (2:ℚ)^(n i) :=
  (inverseQ (tolQ h)).change fun _ => by simp [Dyadic.tol]

theorem negative (h : Qval w p) : Bit w fun i => decide (p i < 0) := by
  unfold Qval ratWord SectionE.SignedRationalNormalization.encode at h
  apply Fast.change (left h)
  intro i
  congr 1
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,← not_le,← not_le,Rat.num_nonneg]

theorem less (a : Qval w p) (b : Qval w q) : Bit w fun i => decide (p i < q i) :=
  (negative (subQ a b)).change fun _ => by simp

theorem maxQ (a : Qval w p) (b : Qval w q) : Qval w fun i => max (p i) (q i) := by
  refine ((less a b).branch b a).change fun i => ?_
  simp only [decide_eq_true_eq]
  split
  next h => exact congrArg ratWord (max_eq_right h.le).symm
  next h => exact congrArg ratWord (max_eq_left (le_of_not_gt h)).symm

theorem minQ (a : Qval w p) (b : Qval w q) : Qval w fun i => min (p i) (q i) := by
  refine ((less a b).branch a b).change fun i => ?_
  simp only [decide_eq_true_eq]
  split
  next h => exact congrArg ratWord (min_eq_left h.le).symm
  next h => exact congrArg ratWord (min_eq_right (le_of_not_gt h)).symm

open VertexDecision.Cap.Pins VertexDecision.Cap.Pins.Parameters
open VertexDecision.Trace.Build

theorem areaT (h : Len w n) : Len w fun x => area (n x) :=
  (Len.const 2592004992).mul (powLen (((Len.const 416).add
    ((Len.const 295).mul (((Len.const 12).mul h).add (Len.const 1)))).add (Len.const 1)) 2)

variable {d : A → ℕ}
theorem treeT (h : Len w n) (z : Len w m) (d1 : Len w d) :
    Len w fun i => treeBits (n i) (45*m i) (4*m i) (4*m i) (d i) := by
  have r := (Len.const 45).mul z
  have u := (Len.const 4).mul z
  have t := (powLen (u.add (Len.const 1)) 2).mul ((h.add r).add (Len.const 12))
  have b := (Len.const 32).mul (((d1.add t).add h).add (Len.const 1))
  have f := (b.add ((((Len.const 2).mul b).add (Len.const 2)).mul u)).add (Len.const 1)
  exact (((Len.const 3).mul d1).add (Len.const 2)).add f

theorem baseT (h : Len w n) (z : Len w m) : Len w fun x => baseBits (n x) (m x) := by
  have r := (Len.const 45).mul z
  have u := (Len.const 4).mul z
  have k := ((Len.const 4).mul ((h.add h).add (Len.const 1))).add (Len.const 2)
  have t := (u.add (((k.mul r).add (Len.const 1)).mul r)).add (Len.const 2)
  exact ((h.add (Len.const 5)).add t).add (treeT h z (Len.const 1))

theorem fixedT (h : Len w n) (z : Len w m) : Len w fun x => fixedBits (n x) (m x) := by
  have t := baseT h z
  have j := ((t.add ((Len.const 45).mul z)).add ((Len.const 4).mul z)).add (Len.const 1)
  exact t.add ((Len.const (constructionBits 0 0+1)).mul ((Len.const 2000).mul j))

theorem precT (h : Len w n) (z : Len w m) : Len w fun x => precision (n x) (m x) := by
  have r := (Len.const 45).mul z
  have k := (h.add ((Len.const 11000).mul (h.add (Len.const 1)))).add ((Len.const 336).mul r)
  have t := (k.add ((Len.const 212).mul r)).add (Len.const 12)
  exact (Len.const 500000000).mul (t.add (Len.const 1))

theorem inputT (h : Len w n) (t : Len w m) :
    Len w fun x => inputBits (n x) (fixedBits (n x) (m x)) (m x) := by
  have l := fixedT h t
  have b := powLen ((precT l t).add (Len.const 1)) 5
  have y := ((l.add (treeT h t b)).add ((Len.const 3).mul b)).add (Len.const 2)
  have r := (Len.const 45).mul t
  have k := (y.add ((Len.const 11000).mul (l.add (Len.const 1)))).add ((Len.const 336).mul r)
  exact (((Len.const 53000).mul (k.add (Len.const 1))).add ((Len.const 212).mul r)).add (Len.const 1)

theorem sampleT (h : Len w n) (i : ℕ) :
    Qval w fun x => Sampling.rational (n x) i := tolQ (powLen (h.add (Len.const 1)) (i+1))

end Param
end
end VertexMachine

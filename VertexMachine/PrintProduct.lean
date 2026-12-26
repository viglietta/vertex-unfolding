import VertexMachine.SourceRows
import VertexMachine.Surface
import VertexDecision.WriteTable
import ConvexUnfolding.Nets.Registered.AnnW
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open TargetRuntime.BinaryArithmetic
open SectionF.RegisteredListFold (foldWord foldWord_spec foldWord_polyTime)

variable {A B : Type} {w : A → Word} {u : B → Word}

structure QXYZ (w : A → Word) (p : A → Alg.P) : Prop where
  x : Qval w fun i => (p i).1
  y : Qval w fun i => (p i).2.1
  z : Qval w fun i => (p i).2.2

theorem QXYZ.via {p : A → Alg.P} (h : QXYZ w p) (j : B → A)
    (s : Fast u (fun b => w (j b))) : QXYZ u fun b => p (j b) :=
  ⟨h.x.via j s,h.y.via j s,h.z.via j s⟩

theorem QXYZ.const (p : Alg.P) : QXYZ w fun _ => p :=
  ⟨Fast.const _,Fast.const _,Fast.const _⟩

private def multiplyBits (x : Word) := trim (multiplyWord x)

private theorem mult_time : PolyTime multiplyBits :=
  polyTime_comp (g:=trim) (f:=multiplyWord) trim_polyTime multiplyWord_polyTime

private theorem mult_spec (m n : ℕ) :
    multiplyBits (pairWords (natBits m) (natBits n)) = natBits (m*n) := by
  apply SectionI.Reg2.trim_natBits
  rw [multiplyWord_pair_value,natBits_value,natBits_value]

private theorem mult_bound (a b : Word) :
    (multiplyBits (pairWords a b)).length ≤ a.length + 1 * b.length + 0 := by
  apply trim_length_of_value_lt
  rw [multiplyWord_pair_value,one_mul,add_zero,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (SectionI.Reg2.value_lt_pow a) (SectionI.Reg2.value_lt_pow b)

private theorem fold_spec (l : List ℕ) (n : ℕ) :
    ((l.map natBits).foldl (fun a b => multiplyBits (pairWords a b)) (natBits n)) =
      natBits (n * l.prod) := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.foldl_cons,mult_spec,ih,List.prod_cons,mul_assoc]

theorem natProduct {l : A → List ℕ} (h : Rows w l (fun _ => natBits)) :
    Fast w fun x => natBits (l x).prod := by
  have t := ((Fast.const (natBits 1)).pair h).call
    (foldWord_polyTime multiplyBits mult_time 1 0 mult_bound)
  refine t.change fun x => ?_
  rw [foldWord_spec,fold_spec,one_mul]

theorem castBits {n : A → ℕ} (h : Fast w fun x => natBits (n x)) :
    Qval w fun x => (n x : ℚ) := by
  refine (h.call Bridge.Emit.Q.cast_poly).change fun x => ?_
  rw [Bridge.Emit.Q.cast_spec,natBits_value]

theorem denBits {a : A → ℚ} (h : Qval w a) : Fast w fun x => natBits (a x).den := by
  unfold Qval ratWord SectionE.SignedRationalNormalization.encode at h
  exact right (right h)

theorem QXYZ.den {p : A → Alg.P} (h : QXYZ w p) :
    Fast w (fun x => natBits ((p x).1.den * (p x).2.1.den * (p x).2.2.den)) := by
  have y := ((denBits h.x).pair (denBits h.y)).call mult_time
  refine ((y.pair (denBits h.z)).call mult_time).change fun x => ?_
  rw [mult_spec,mult_spec]

end
end VertexMachine

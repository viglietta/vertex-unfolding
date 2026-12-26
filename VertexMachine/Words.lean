import Blooming.SearchRat
import Bridge.EmitRat
import VertexDecision.BinaryModels
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w f g : A → Word} {n m : A → ℕ} {u : B → Word}

theorem left (h : Fast w (fun x => pairWords (f x) (g x))) : Fast w f :=
  (h.call firstWord_polyTime).change fun _ => firstWord_pair _ _

theorem right (h : Fast w (fun x => pairWords (f x) (g x))) : Fast w g :=
  (h.call secondWord_polyTime).change fun _ => secondWord_pair _ _

theorem changeNat (h : Len w n) (e : ∀ x, n x = m x) : Len w m :=
  h.change fun x => congrArg rep (e x)

theorem eqNat (a : Len w n) (b : Len w m) :
    Bit w (fun x => decide (n x = m x)) := by
  apply Fast.change (a.eq b)
  intro x
  simp [rep,List.replicate_inj]

theorem codeEq (n : ℕ) :
    Binary.number n = true :: Bloom.Search.Binary.natural n := by
  have e (k m : ℕ) : Binary.low k m = Bridge.Controller.field k m := by
    induction k generalizing m with
    | zero => rfl
    | succ k ih =>
      rw [Binary.low,Bridge.Controller.field,ih]
      congr 1

  simp only [Binary.number,Binary.unary,Bloom.Search.Binary.natural,
    Bloom.Search.Binary.unary,List.replicate_succ,List.cons_append,e]

theorem emitN {a : A → ℕ} (h : Fast w (fun x => natBits (a x))) :
    Fast w (fun x => Binary.number (a x)) :=
  ((Fast.const [true]).cat h.natural).change fun _ => (codeEq _).symm

theorem mag (h : Len w n) : Fast w (fun x => natBits (n x)) := by
  have p := ((h.call lenW_polyTime).call Bridge.Emit.Q.cast_poly).call secondWord_polyTime
  have t := p.call firstWord_polyTime
  refine t.change fun x => ?_
  simp only [Bridge.Emit.Q.cast_spec,lenW_value,rep,List.length_replicate,ratWord,
    SectionE.SignedRationalNormalization.encode,secondWord_pair,firstWord_pair]
  simp

theorem emitNat (h : Len w n) : Fast w (fun x => Binary.number (n x)) := emitN (mag h)

abbrev Qval (w : A → Word) (z : A → ℚ) := Fast w fun x => ratWord (z x)

theorem binaryOp {op : Word → Word → Word} {k : ℚ → ℚ → ℚ}
    (p : ∀ {i j : Word → Word}, PolyTime i → PolyTime j → PolyTime (fun x => op (i x) (j x)))
    (spec : ∀ a b, op (ratWord a) (ratWord b) = ratWord (k a b))
    {a b : A → ℚ} (s : Qval w a) (t : Qval w b) : Qval w fun x => k (a x) (b x) := by
  obtain ⟨i,l,e⟩ := s
  obtain ⟨j,r,d⟩ := t
  exact ⟨_,p l r,fun x => by rw [e,d,spec]⟩

open Bridge.Emit.Q in
theorem addQ {a b : A → ℚ} (s : Qval w a) (t : Qval w b) :
    Qval w fun x => a x + b x := binaryOp (op:=add) (k:=(· + ·)) add_poly add_spec s t

open Bridge.Emit.Q in
theorem subQ {a b : A → ℚ} (s : Qval w a) (t : Qval w b) :
    Qval w fun x => a x - b x := binaryOp (op:=sub) (k:=(· - ·)) sub_poly sub_spec s t

open Bridge.Emit.Q in
theorem mulQ {a b : A → ℚ} (s : Qval w a) (t : Qval w b) :
    Qval w fun x => a x * b x := binaryOp (op:=mul) (k:=(· * ·)) mul_poly mul_spec s t

open Bridge.Emit.Q in
theorem divQ {a b : A → ℚ} (s : Qval w a) (t : Qval w b) :
    Qval w fun x => a x / b x := binaryOp (op:=div) (k:=(· / ·)) div_poly div_spec s t

abbrev Zval (w : A → Word) (z : A → ℤ) := Qval w (fun x => (z x : ℚ))

theorem emitInt {z : A → ℤ} (p : Zval w z) : Fast w fun x => Binary.integer (z x) := by
  unfold Zval Qval ratWord SectionE.SignedRationalNormalization.encode at p
  have h := (left p).cat (emitN (left (right p)))
  apply h.change
  intro x
  simp [Binary.integer]
  rfl

end
end VertexMachine

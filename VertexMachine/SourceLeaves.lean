import VertexMachine.SourcePackets
import VertexMachine.Surface
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.RealSystem
namespace VertexMachine.Source
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}

open Circuit
open Board (sum)
variable {P Q : (x : A) → Plan (Fin (n x))}

open ETR
variable {t r : (x : A) → Term (Fin (n x))} {f g : (x : A) → Formula (Fin (n x))}
  {z : A → ℤ} {v : A → Word} {b : A → Bool}

def intVal (s : Word) : ℤ :=
  if s.headD false then -((raw s.tail).1:ℤ) else ((raw s.tail).1:ℤ)

theorem intVal_ok (i : ℤ) (s : Word) :
    intVal (Binary.integer i ++ s) = i := by
  simp only [intVal,Binary.integer,List.cons_append,List.headD_cons,List.tail_cons,
    read_eq,decide_eq_true_eq]
  split <;> omega

theorem intValT (a : Fast w v) : Zval w (fun x => intVal (v x)) := by
  have p := a.tail.numBits.call Bridge.Emit.Q.cast_poly
  simp only [Bridge.Emit.Q.cast_spec] at p
  have q := subQ (a:=fun _ => 0) (Fast.const _) p
  apply (a.sign.branch q p).change
  intro x
  simp only [intVal,raw,← bits_number,zero_sub]
  split <;> simp

def safeVar (n i : ℕ) : Term (Fin n) :=
  if h : i < n then .var ⟨i,h⟩ else .int 0

theorem varVal_ok {n : ℕ} (i : Fin n) (s : Word) :
    safeVar n (min (raw (Binary.number i.val ++ s)).1 n) = .var i := by
  simp [safeVar,read_eq,i.isLt]

theorem zeroTerm (a : Len w n) :
    TRead w (fun x => (Term.int 0 : Term (Fin (n x)))) :=
  arInt (z:=fun _ => 0) a (Fast.const _)

theorem safeVarT (a : Len w n) (p : Len w m) :
    TRead w (fun x => safeVar (n x) (m x)) := by
  let S := { x // m x < n x }
  let i (x : S) : Fin (n x.val) := ⟨m x.val,x.property⟩
  have q := arVar (i:=i) (p.via (v:=fun x : S => w x.val) Subtype.val (Fast.self _))
  obtain ⟨g,h,e⟩ := q
  have f : Bit w (fun x => decide (m x < n x)) := by
    apply (eqNat (len_min (p.add (Len.const 1)) a) (p.add (Len.const 1))).change
    intro x
    by_cases hl : m x < n x
    · simp [hl]
    · simp [hl,min_eq_right (show n x ≤ m x+1 by omega),show n x ≠ m x+1 by omega]
  apply (f.branch ((Fast.self w).call h) (zeroTerm a)).change
  intro x
  dsimp only
  by_cases he : m x < n x
  · simpa only [safeVar,decide_eq_true he,ite_true,dite_eq_left he] using e ⟨x,he⟩
  · simp [safeVar,he]

theorem atMost {i k : A → ℕ} (a : Len w i) (p : Len w k) :
    Bit w (fun x => decide (i x ≤ k x)) := by
  apply (eqNat (len_min a p) a).change
  intro x
  simp


end
end VertexMachine.Source

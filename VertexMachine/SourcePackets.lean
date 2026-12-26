import VertexMachine.SourceLiteral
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

def ar {n : ℕ} (a : Term (Fin n)) :=
  pairWords (Binary.term a) (pairWords (rep (weight a)) (pack (Plan.arith a)))
def fo {n : ℕ} (a : Formula (Fin n)) :=
  pairWords (Binary.body a) (pairWords (rep (mass a)) (pack (Plan.code a)))

abbrev TRead (w : A → Word) {n : A → ℕ} (a : (x : A) → Term (Fin (n x))) :=
  Fast w fun x => ar (a x)
abbrev FRead (w : A → Word) {n : A → ℕ} (a : (x : A) → Formula (Fin (n x))) :=
  Fast w fun x => fo (a x)

theorem arWord (h : TRead w t) : Fast w (fun x => Binary.term (t x)) := VertexMachine.left h
theorem arMass (h : TRead w t) : Len w (fun x => weight (t x)) :=
  VertexMachine.left (VertexMachine.right h)
theorem arPlan (h : TRead w t) : Ready w (fun x => Plan.arith (t x)) :=
  VertexMachine.right (VertexMachine.right h)
theorem foWord (h : FRead w f) : Fast w (fun x => Binary.body (f x)) := VertexMachine.left h
theorem foMass (h : FRead w f) : Len w (fun x => mass (f x)) :=
  VertexMachine.left (VertexMachine.right h)
theorem foPlan (h : FRead w f) : Ready w (fun x => Plan.code (f x)) :=
  VertexMachine.right (VertexMachine.right h)

theorem arVar {i : (x : A) → Fin (n x)} (h : Len w fun x => (i x).val) :
    TRead w (fun x => Term.var (i x)) :=
  ((Fast.const [false,false]).cat (emitNat h)).pair ((Len.const 1).pair (inputT (i:=i) h))

theorem arInt (h : Len w n) (p : Fast w (fun x => Binary.integer (z x))) :
    TRead w (fun x => (Term.int (z x) : Term (Fin (n x)))) := by
  have d : Len w (fun x => digits (z x)) :=
    headLen (r:=fun x => Binary.low (digits (z x)) (z x).natAbs) p.tail
  exact ((Fast.const [false,true]).cat p).pair
    ((d.add (Len.const 1)).pair (signedT (z:=z) h p))

theorem foConst (u : Bit w b) :
    FRead w (fun x => (Formula.const (b x) : Formula (Fin (n x)))) := by
  apply (u.branch (Fast.const (fo (Formula.const true : Formula (Fin 0))))
    (Fast.const (fo (Formula.const false : Formula (Fin 0))))).change
  intro x
  dsimp only
  cases b x <;> rfl

theorem branch {y : (x : A) → X x → Word} {i j : (x : A) → X x}
    (u : Bit w b) (p : Fast w (fun x => y x (i x))) (q : Fast w (fun x => y x (j x))) :
    Fast w (fun x => y x (if b x then i x else j x)) := by
  apply (u.branch p q).change
  intro x
  split <;> rfl

theorem arBranch (u : Bit w b) (p : TRead w t) (q : TRead w r) :
    TRead w (fun x => if b x then t x else r x) := branch (y:=fun _ => ar) u p q
theorem foBranch (u : Bit w b) (p : FRead w f) (q : FRead w g) :
    FRead w (fun x => if b x then f x else g x) := branch (y:=fun _ => fo) u p q

theorem arAdd (p : TRead w t) (q : TRead w r) :
    TRead w (fun x => .add (t x) (r x)) := by
  have a := arPlan p
  have b := arPlan q
  exact ((Fast.const [true,false,false]).cat ((arWord p).cat (arWord q))).pair
    ((((arMass p).add (arMass q)).add (Len.const 1)).pair (pairT' .add a b))

theorem arSub (p : TRead w t) (q : TRead w r) :
    TRead w (fun x => .sub (t x) (r x)) := by
  have a := arPlan p
  have b := arPlan q
  exact ((Fast.const [true,false,true]).cat ((arWord p).cat (arWord q))).pair
    ((((arMass p).add (arMass q)).add (Len.const 1)).pair (pairT' .sub a b))

theorem arMul (p : TRead w t) (q : TRead w r) :
    TRead w (fun x => .mul (t x) (r x)) := by
  have a := arPlan p
  have b := arPlan q
  exact ((Fast.const [true,true]).cat ((arWord p).cat (arWord q))).pair
    ((((arMass p).add (arMass q)).add (Len.const 1)).pair (pairT' .mul a b))

theorem foEq (p : TRead w t) (q : TRead w r) :
    FRead w (fun x => .eq (t x) (r x)) := by
  have a := arPlan p
  have b := arPlan q
  exact ((Fast.const [false,true,false]).cat ((arWord p).cat (arWord q))).pair
    ((((arMass p).add (arMass q)).add (Len.const 1)).pair (pairT' .sub a b))

theorem foLe (p : TRead w t) (q : TRead w r) :
    FRead w (fun x => .le (t x) (r x)) := by
  have a := arPlan p
  have b := arPlan q
  exact ((Fast.const [false,true,true]).cat ((arWord p).cat (arWord q))).pair
    ((((arMass p).add (arMass q)).add (Len.const 1)).pair (pairT' .sub (pairT' .add a (singleT .mul guessT)) b))

theorem foLt (p : TRead w t) (q : TRead w r) :
    FRead w (fun x => .lt (t x) (r x)) := by
  have a := arPlan p
  have b := arPlan q
  exact ((Fast.const [true,false,false]).cat ((arWord p).cat (arWord q))).pair
    ((((arMass p).add (arMass q)).add (Len.const 1)).pair (pairT' .sub (pairT' .mul (pairT' .sub b a) (singleT .mul guessT)) unitT))

theorem foAnd (p : FRead w f) (q : FRead w g) :
    FRead w (fun x => .and (f x) (g x)) := by
  have a := foPlan p
  have b := foPlan q
  exact ((Fast.const [true,false,true]).cat ((foWord p).cat (foWord q))).pair
    ((((foMass p).add (foMass q)).add (Len.const 1)).pair (pairT' .add (singleT .mul a) (singleT .mul b)))

theorem foOr (p : FRead w f) (q : FRead w g) :
    FRead w (fun x => .or (f x) (g x)) := by
  have a := foPlan p
  have b := foPlan q
  exact ((Fast.const [true,true]).cat ((foWord p).cat (foWord q))).pair
    ((((foMass p).add (foMass q)).add (Len.const 1)).pair (pairT' .mul a b))

end
end VertexMachine.Source

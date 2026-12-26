import VertexDecision.UniversalWideTimeVectors

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


open DiskSection
open VertexMachine.Board (Small)
open VertexMachine.Print (V Vals)
variable {z : A → Alg.Frame} {t : A → ℚ}

theorem trialT (a : Print.Chart w z) (j : Fin 4) (g : Fin 3)
    (s : Qval w t) {T : A → ℚ} (r : Qval w T) :
    Small w fun x => trial (z x) g j (t x) (T x) := by
  apply Print.firstSmall
  intro k
  apply Print.allSmall (List.finRange 22)
  intro i
  have b := a.panel j (ShortBand.keep g i) s
  have c := a.panel j (ShortBand.keep g (ShortBand.next i)) s
  apply Print.neZero
  exact addQ (Print.orient b c (a.top j k r))
    (mulQ (divQ (Print.orient b c (a.origin (ShortBand.keep g i))) s) (subQ r s))

theorem tipT (a : Print.Chart w z) (j : Fin 4) (g : Fin 3) (s : Qval w t) :
    QXYZ w fun x => tip (z x) g j (t x) := by
  let u := fun x => topLevel (z x) (t x)
  have hi : Qval w u := mulQ (mulQ (Param.constant 1000) a.m) s
  exact Print.chooseXYZ (trialT a j g s hi)
    (p:=fun k x => Alg.output ((z x).top j k (u x))) (fun k => a.top j k hi)

theorem planeShiftT (a : Print.Chart w z) {x y u : A → Alg.Q}
    (b : V w x) (c : V w y) (h : V w u) :
    Vals w fun i => planeShift (z i) (x i) (y i) (u i) := by
  have P := a.p 0
  have Q := a.p 1
  have R := a.p 2
  have d := subQ (mulQ (subQ Q.x P.x) (subQ R.y P.y)) (mulQ (subQ Q.y P.y) (subQ R.x P.x))
  have g := divQ (subQ (mulQ (subQ Q.z P.z) (subQ R.y P.y))
    (mulQ (subQ Q.y P.y) (subQ R.z P.z))) d
  have f := divQ (subQ (mulQ (subQ Q.x P.x) (subQ R.z P.z))
    (mulQ (subQ Q.z P.z) (subQ R.x P.x))) d
  exact ⟨b,c,addQ (addQ h (mulQ g b)) (mulQ f c)⟩

theorem documentT (a : Print.Chart w z) (j : Fin 4) (g : Fin 3) (s : Qval w t) :
    Fast w fun x => patchCode (document (z x) g j (t x)) := by
  have r (l : List (Fin 3)) :
      Fast w fun x => encodeList (l.map fun i => Print.xyz ((z x).p ((z x).order i))) := by
    induction l with
    | nil => exact Fast.const []
    | cons i l ih =>
      have p : QXYZ w fun x => (z x).p ((z x).order i) := a.base i
      exact (Print.toCode p).pair ih
  let k := fun x => Alg.Q.read (t x)*Alg.Q.read (z x).m/Alg.Q.read 3000
  have zero : V w fun _ => Alg.Q.read 0 := Param.constant 0
  have l : V w k := divQ (mulQ s a.m) (Param.constant 3000)
  have h₁ : V w fun x => Alg.Q.read (t x)*(z x).bias j := mulQ s (a.bias j)
  have h₂ : V w fun x => (z x).hand*k x := mulQ a.hand l
  have h₃ : V w fun x => (z x).slope*k x := mulQ a.slope l
  have h₄ : V w fun x => (z x).offset*k x := mulQ a.offset l
  have h₅ : V w fun x => (z x).offset*k x*(z x).h :=
    mulQ h₄ (subQ (divQ a.E a.F) (Param.constant 1))
  have h₆ : V w fun x => Alg.Q.read (t x) := s
  exact (Fast.const (VertexMachine.key g)).pair ((r (List.finRange 3)).pair
    ((Print.toCode (tipT a j g s)).pair ((Print.toCode (planeShiftT a zero h₁ h₆)).pair
      ((Print.toCode (planeShiftT a h₂ h₃ zero)).pair
        ((Print.toCode (planeShiftT a zero h₄ zero)).pair
          (Print.toCode (planeShiftT a zero h₅ zero)))))))

end VertexDecision.Universal.WideTime

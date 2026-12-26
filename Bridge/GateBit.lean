import Bridge.Verifier
import ConvexUnfolding.Machines.RationalRegisters

namespace Bridge.GateBit
open Complexity Complexity.StackProgram ConvexUnfolding
open Complexity.StackMachine (Registers set)
open ConvexUnfolding.CNSVerifier (pull liftProgram lift_exec)
open SectionI.Strong SectionE.RegisteredBooleanWords

def query : Rule → Word → Word
  | .weak => SectionG.VerifierFinal.V
  | .strict => StrongVerifier.VS

theorem poly (r : Rule) : PolyTime (query r) := by
  cases r with
  | weak => exact SectionG.VerifierFinal.V_polyTime
  | strict => exact StrongVerifier.VS_polyTime

theorem singleton (r : Rule) (input : Word) :
    query r input = [(query r input).headD false] := by
  cases r with
  | weak =>
    simp only [query,SectionG.VerifierFinal.V,SectionG.PaddedAssembly.verifierW,
      combine_spec,List.headD_cons]
  | strict =>
    simp only [query,StrongVerifier.VS,StrongVerifier.verifierSW,
      combine_spec,List.headD_cons]

theorem spec (r : Rule) (bits w : Word) :
    query r (pairWords bits w) = [Verifier.padded r bits w] := by
  rw [singleton]
  cases r with
  | weak => exact congrArg (fun b => [b]) (SectionG.VerifierFinal.V_spec bits w)
  | strict => exact congrArg (fun b => [b]) (StrongVerifier.VS_spec bits w)

structure Routine (f : Word → Word) where
  Label : Type
  encoding : Encoding Label
  program : Program 2 Label
  cost : Nat → Nat
  bound : PolynomialBound cost
  clean : ∀ x : Word, ∃ time, time ≤ cost x.length ∧
    Exec program program.start (TapeToStacks.regs x [] []) time
      (true,TapeToStacks.regs (f x) [] [])

theorem routine {f : Word → Word} (hf : PolyTime f) : Nonempty (Routine f) := by
  obtain ⟨M,c,k,fast⟩ := hf
  refine ⟨⟨_,TapeToStacks.normalEncoding M,TapeToStacks.normalized M,
    fun n => 18*(n+powerBound c k n+2),
    (PolynomialBound.constant 18).mul ((PolynomialBound.identity.add
      (PolynomialBound.power c k)).add (PolynomialBound.constant 2)),?_⟩⟩
  intro x
  obtain ⟨fuel,tape,lim,run,out⟩ := fast x
  obtain ⟨time,step,ok⟩ := TapeToStacks.exec_normalized M fuel x tape run
  rw [out] at ok
  exact ⟨time,by omega,ok⟩

namespace Routine
variable {f : Word → Word} (R : Routine f) {k : Nat} (atReg : Fin 3 → Fin (k+1))

def call : Program k R.Label := liftProgram atReg R.program

theorem runs (inj : Function.Injective atReg) (r : Registers k)
    (one : r (atReg 1) = []) (two : r (atReg 2) = []) :
    ∃ t, t ≤ R.cost (r (atReg 0)).length ∧
      Exec (R.call atReg) (R.call atReg).start r t
        (true,set r (atReg 0) (f (r (atReg 0)))) := by
  have eq : pull atReg r = TapeToStacks.regs (r (atReg 0)) [] [] := by
    funext i
    rcases TapeToStacks.fin_three_cases i with rfl|rfl|rfl
    · rfl
    · exact one
    · exact two
  obtain ⟨t,b,h⟩ := R.clean (r (atReg 0))
  obtain ⟨out,ok,hp,hf⟩ := lift_exec atReg inj h r eq
  have same : out = set r (atReg 0) (f (r (atReg 0))) := by
    refine TargetRuntime.BinaryRational.pull_frame_eq atReg r _ _ ?_ hf
      (CNSVerifier.frame_set atReg r 0 _)
    rw [hp,CNSVerifier.pull_set atReg inj,eq,TapeToStacks.set_regs_zero]
  rw [same] at ok
  exact ⟨t,b,ok⟩

end Routine

theorem query_program (r : Rule) : Nonempty (Routine (query r)) := routine (poly r)

end Bridge.GateBit

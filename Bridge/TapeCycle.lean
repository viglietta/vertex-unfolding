import Bridge.BoxRoutine

namespace Bridge.Cycle
open Complexity StackCompiler Anchored

abbrev Label (D : Machine) := Sum Bool (Fin (D.states+1))

def enc (D : Machine) : StackProgram.Encoding (Label D) :=
  StackProgram.Encoding.sum StackProgram.Encoding.bool (StackProgram.Encoding.fin D.states)

def program (D : Machine) : StackSimulation.Program (Label D) where
  start := .inl false
  code q a := match q with
    | .inl false => match a with
      | .bit false => .step a .left (.inr D.start)
      | .bit true => .step a .right (.inl true)
      | _ => .halt false
    | .inl true => .halt (a == .bit true)
    | .inr i => match D.code i a with
      | .halt true => .step a .stay (.inl false)
      | .halt false => .halt false
      | .step b d j => .step b d (.inr j)

abbrev drive (D : Machine) := StackSimulation.compile (program D) (enc D)

theorem body_code (D : Machine) (q : Fin (D.states+1)) (a : Symbol) :
    (drive D).code ((enc D).encode (.inr q)) a =
      continueInstruction (fun i => (enc D).encode (.inr i))
        (drive D).start a (D.code q a) := by
  unfold drive
  rw [StackSimulation.compile_code]
  cases h : D.code q a with
  | halt b => cases b <;> simp [program,h,StackSimulation.compileOp,
      continueInstruction,StackSimulation.compile]
  | step => simp [program,h,StackSimulation.compileOp,continueInstruction]; rfl

theorem ready_code (D : Machine) :
    (drive D).code (drive D).start (.bit false) =
      .step (.bit false) .left ((enc D).encode (.inr D.start)) :=
  StackSimulation.compile_code (program D) (enc D) (.inl false) (.bit false)

theorem last_code (D : Machine) :
    (drive D).code (drive D).start (.bit true) =
      .step (.bit true) .right ((enc D).encode (.inl true)) :=
  StackSimulation.compile_code (program D) (enc D) (.inl false) (.bit true)

theorem answer_code (D : Machine) (b : Bool) :
    (drive D).code ((enc D).encode (.inl true)) (.bit b) = .halt b := by
  unfold drive
  rw [StackSimulation.compile_code]
  cases b <;> rfl

variable {cap : Nat} {x : Word} {t : Tape} {b : Bool}

theorem first (fit : Fits cap (done (b::x)) t) : t.read = .bit b := fit.read.symm

theorem final (D : Machine) (fit : Fits cap (done [true,b]) t) :
    ∃ n u, run (drive D) n ⟨(drive D).start,t⟩ = some (b,u) ∧ u.size ≤ cap := by
  have head := first fit
  have wr : t.write (.bit true) = t := head ▸ write_read_of_nonempty t fit.nonblank
  have next : (t.move .right).read = .bit b := (fit.equiv.move .right).read.symm
  refine ⟨2,t.move .right,?_,?_⟩
  · simp only [run,head,last_code,wr,next,answer_code]
  · have ne := fit.nonblank
    have bound := fit.size
    obtain ⟨l,r⟩ := t
    cases r <;> simp [Tape.move,Tape.size] at ne bound ⊢ <;> omega

inductive Trace (f : Word → Word) (p : Nat) : Word → Bool → Prop where
  | finish {x : Word} {b : Bool} (small : (false::x).length ≤ p)
      (out : f (false::x) = [true,b]) : Trace f p (false::x) b
  | next {x y : Word} {b : Bool} (small : (false::x).length ≤ p)
      (out : f (false::x) = false::y) (rest : Trace f p (false::y) b) :
      Trace f p (false::x) b

variable {f : Word → Word} {p : Nat}

theorem execute (P : Routine f) (large : ∀ k, k ≤ p → P.bound k ≤ cap)
    (history : Trace f p x b) (fit : Fits cap (done x) t) :
    ∃ n u, run (drive P.D) n ⟨(drive P.D).start,t⟩ = some (b,u) ∧ u.size ≤ cap := by
  induction history generalizing t with
  | @finish x b small out =>
    obtain ⟨time,v,ran,ok⟩ := P.works _ cap _ (large _ small) fit.rewind
    rw [out] at ok
    obtain ⟨n,u,last,bound⟩ := final P.D ok
    have go := run_continue P.D (drive P.D) _ _ (body_code P.D) time _ v ran ok.nonblank
      n (b,u) last
    refine ⟨time+n+1,u,?_,bound⟩
    have wr : t.write (.bit false) = t := first fit ▸ write_read_of_nonempty t fit.nonblank
    simp only [run,first fit,ready_code,wr]
    exact go
  | @next x y b small out _ ih =>
    obtain ⟨time,v,ran,ok⟩ := P.works _ cap _ (large _ small) fit.rewind
    rw [out] at ok
    obtain ⟨n,u,last,bound⟩ := ih ok
    have go := run_continue P.D (drive P.D) _ _ (body_code P.D) time _ v ran ok.nonblank
      n (b,u) last
    refine ⟨time+n+1,u,?_,bound⟩
    have wr : t.write (.bit false) = t := first fit ▸ write_read_of_nonempty t fit.nonblank
    simp only [run,first fit,ready_code,wr]
    exact go

def machine (B P : Machine) :=
  sequenceMachine (StackInit.initMachine 2) (sequenceMachine B (drive P))

theorem process {g : Word → Word} (B : Routine g) (P : Routine f) (w : Word)
    (boot : B.bound w.length ≤ cap) (large : ∀ k, k ≤ p → P.bound k ≤ cap)
    (history : Trace f p (g w) b) :
    ∃ n u, runInput (machine B.D P.D) n w = some (b,u) ∧ u.size ≤ cap := by
  obtain ⟨time,v,hv,ok⟩ := B.works w cap _ boot (start w (Nat.le_trans (B.enough _) boot))
  obtain ⟨n,u,hu,bound⟩ := execute P large history ok
  have second := sequence_run B.D (drive P.D) time n ⟨B.D.start,home w⟩ v
    (b,u) hv ok.nonblank hu
  have whole := sequence_run (StackInit.initMachine 2) (sequenceMachine B.D (drive P.D))
    (StackInit.initBudget 2 w.length) (time+n)
    (initial (StackInit.initMachine 2) w) (home w) (b,u)
    (StackInit.initMachine_run 2 w) (by simp [home,StackInit.initialTape]) second
  exact ⟨_,u,whole,bound⟩

theorem space {g : Word → Word} {L : Word → Bool} {size : Nat → Nat}
    (setup : PolyTime g) (step : PolyTime f) (poly : PolynomialBound size)
    (correct : ∀ w, Trace f (size w.length) (g w) (L w)) :
    TapeSpace.InPSPACE (fun w => L w = true) := by
  obtain ⟨B⟩ := compile_routine setup
  obtain ⟨P⟩ := compile_routine step
  obtain ⟨c,k,bound⟩ := P.poly
  let limit := fun n => B.bound n + powerBound c k (size n)
  have ok (w : Word) :
      ∃ n u, runInput (machine B.D P.D) n w = some (L w,u) ∧ u.size ≤ limit w.length := by
    apply process B P w (Nat.le_add_right ..) _ (correct w)
    intro i le
    apply Nat.le_trans (bound i)
    apply Nat.le_trans _ (Nat.le_add_left ..)
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right le 1) k)
  refine ⟨machine B.D P.D,(TapeSpace.final_iff _).mpr ?_,?_⟩
  · refine ⟨limit,B.poly.add ((PolynomialBound.power c k).comp poly),fun w => ?_⟩
    obtain ⟨n,u,h,b⟩ := ok w
    exact ⟨n,_,u,h,b⟩
  · intro w
    obtain ⟨n,u,h,_⟩ := ok w
    exact (TapeSpace.result h).symm

end Bridge.Cycle

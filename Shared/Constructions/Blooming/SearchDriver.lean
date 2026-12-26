import Blooming.SearchJobs

namespace Bloom.Search.Binary
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SingleCut

structure RealProcedure where
  init : Word → Word
  update : Word → Word
  answer : Word → Bool
  c : Nat
  k : Nat
  init_time : PolyTime init
  step_time : PolyTime update
  trace : ∀ x, Cycle.Trace update (powerBound c k x.length) (init x) (answer x)
  spec : ∀ x, answer x = true ↔ Disjunction x

namespace Driver

open ControllerRun

structure Service (m : Mode) where
  prompt : Word → Word → Word
  limit : Nat → Nat
  limit_poly : PolynomialBound limit
  job_size : ∀ w z, (prompt w z).length ≤ limit w.length
  init : Word → Word
  update : Word → Word
  answer : Word → Bool
  c : Nat
  k : Nat
  init_time : PolyTime init
  step_time : PolyTime update
  trace : ∀ x, Cycle.Trace update (powerBound c k x.length) (init x) (answer x)
  edgeAt : EdgeTest
  change : ∀ w z, Controller.step (edgeAt w) z = next m w z (answer (prompt w z))
  correct : ∀ {n}, ∀ d : Target.Drawing n, verdict edgeAt d.word = true ↔ Target.Wins d m

def feasibility (P : RealProcedure) (m : Mode) : Service m :=
  ⟨prompt m,limit,limit_poly,job_size m,P.init,P.update,P.answer,P.c,P.k,P.init_time,
    P.step_time,P.trace,test P.answer m,change_eq P.answer m,decision_iff P.spec m⟩

variable {m : Mode}

def outer (w z : Word) := false :: false :: pairWords w z
def inner (w z x : Word) := false :: true :: pairWords (pairWords w z) x
def boot (w : Word) := outer w (start w)

def step (P : Service m) (u : Word) : Word :=
  let x := u.drop 2
  if u[1]? = some true then
    let pair := firstWord x
    let w := firstWord pair
    let z := secondWord pair
    let v := P.update (secondWord x)
    if v.headD false then outer w (next m w z (v[1]?.getD false))
    else inner w z v
  else
    let w := firstWord x
    let z := secondWord x
    match output w z with
    | some b => [true,b]
    | none => inner w z (P.init (P.prompt w z))

def base (l : Nat) := 2*l+1+5*(l+1)*(l+2)
def cap (P : Service m) (l : Nat) :=
  3 + 2*base l + powerBound P.c P.k (P.limit l)

theorem poly (P : Service m) : PolynomialBound (cap P) := by
  have start := ((PolynomialBound.constant 2).mul PolynomialBound.identity).add
    (PolynomialBound.constant 1)
  have s : PolynomialBound base := start.add
    (((PolynomialBound.constant 5).mul (PolynomialBound.identity.add
      (PolynomialBound.constant 1))).mul (PolynomialBound.identity.add (PolynomialBound.constant 2)))
  exact ((PolynomialBound.constant 3).add ((PolynomialBound.constant 2).mul s)).add
    ((PolynomialBound.power P.c P.k).comp P.limit_poly)

variable (P : Service m) {w z : Word} {b : Bool}

theorem start_bound (h : ControllerRun.Executed P.edgeAt w z) :
    (outer w z).length ≤ cap P w.length := by
  have q := work P.edgeAt h
  simp only [outer,List.length_cons,pairWords_length,cap,base]
  omega

theorem service_bound (h : ControllerRun.Executed P.edgeAt w z) (x : Word)
    (hx : x.length ≤ powerBound P.c P.k (P.prompt w z).length) :
    (inner w z x).length ≤ cap P w.length := by
  have q := work P.edgeAt h
  have a := Nat.le_trans hx (powerBound_mono P.c P.k (P.job_size w z))
  simp only [inner,List.length_cons,pairWords_length,cap,base]
  omega

theorem service (h : ControllerRun.Executed P.edgeAt w z) {x : Word} {v : Bool}
    (jobRun : Cycle.Trace P.update (powerBound P.c P.k (P.prompt w z).length) x v)
    (rest : Cycle.Trace (step P) (cap P w.length) (outer w (next m w z v)) b) :
    Cycle.Trace (step P) (cap P w.length) (inner w z x) b := by
  induction jobRun with
  | finish small out =>
    refine .next (service_bound P h _ small) ?_ rest
    simp [step,outer,firstWord_pair,secondWord_pair,out]
  | next small out _ ih =>
    refine .next (service_bound P h _ small) ?_ (ih rest)
    simp [step,inner,firstWord_pair,secondWord_pair,out]

theorem trace (w : Word) :
    Cycle.Trace (step P) (cap P w.length) (boot w) (verdict P.edgeAt w) := by
  obtain ⟨z,p,h⟩ := ControllerRun.complete P.edgeAt w
  suffices ∀ x y, Reach (Controller.Step (P.edgeAt w)) x y →
      ControllerRun.Executed P.edgeAt w x → output w y = some (verdict P.edgeAt w) →
      Cycle.Trace (step P) (cap P w.length) (outer w x) (verdict P.edgeAt w) from
    this _ _ p (.refl _) h
  intro x y path
  induction path with
  | refl x =>
    intro reached done
    refine .finish (start_bound P reached) ?_
    simp [step,firstWord_pair,secondWord_pair,done]
  | @step x y a e _ ih =>
    intro reached done
    cases q : output w x with
    | some ans =>
      have same := Controller.unique (e:=P.edgeAt w) reached p q h
      subst ans
      refine .finish (start_bound P reached) ?_
      simp [step,firstWord_pair,secondWord_pair,q]
    | none =>
      have t := ih (reached.trans (.single e)) done
      have eq : next m w x (P.answer (P.prompt w x)) = y := (P.change w x).symm.trans e
      rw [←eq] at t
      refine .next (start_bound P reached) ?_ (service P reached (P.trace _) t)
      simp [step,inner,firstWord_pair,secondWord_pair,q]

theorem membership (ready : PolyTime boot) (advance : PolyTime (step P)) :
    Target.Member m := by
  refine ⟨fun w => verdict P.edgeAt w = true,?_,fun d => P.correct d⟩
  exact Cycle.space (L := verdict P.edgeAt) ready advance (poly P) (trace P)

end Driver
end Bloom.Search.Binary

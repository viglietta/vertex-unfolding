import Bridge.TapeCycle
import Bridge.GateInitRead

namespace Bridge.PassSearch
open Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SingleCut GateInit Execution

def packet (w z : Word) : Word := false :: pairWords w z

def pass (update : Word → Word) (u : Word) : Word :=
  let z := u.drop 1
  if [decide (GateInit.read z = [])].headD false then
    packet (firstWord z) (update z)
  else true :: GateInit.read z

theorem pass_poly {update : Word → Word} (fast : PolyTime update) : PolyTime (pass update) := by
  have tail : PolyTime (fun u : Word => u.drop 1) :=
    drop_poly polyTime_id (const_poly [false])
  have read := read_poly.comp tail
  exact cond_poly (eq_poly read (const_poly []))
    (cat_poly (const_poly [false]) (pair_poly (firstWord_polyTime.comp tail) (fast.comp tail)))
    (cat_poly (const_poly [true]) read)

theorem boot (r : Rule) : PolyTime (fun w => packet w (initialCode r w)) :=
  cat_poly (const_poly [false]) (boot_poly r)

theorem packet_size (r : Rule) :
    ∃ p, PolynomialBound p ∧ ∀ w z, Path r w z → (packet w z).length ≤ p w.length := by
  obtain ⟨_,p,_,poly,spec⟩ := bounded r
  refine ⟨fun n => n + p n + 2,
    (PolynomialBound.identity.add poly).add (PolynomialBound.constant 2),?_⟩
  intro w z path
  have h := (spec w (fun _ => false)).2 z path 0
  dsimp only at h
  simp only [packet,pairWords,List.length_append,List.length_cons,List.length_replicate]
  omega

variable {r : Rule} {update : Word → Word}

theorem finish {w z : Word} {b : Bool} (h : readAnswer w z = some b) :
    pass update (packet w z) = [true,b] := by
  simp [pass,packet,(read_done w z b).mpr h]

theorem forward (exactStep : ∀ w z, update (pairWords w z) = advance r w z)
    {w z : Word} (h : readAnswer w z = none) :
    pass update (packet w z) = packet w (advance r w z) := by
  simp [pass,packet,(read_pending w z).mpr h,firstWord_pair,exactStep]

theorem trace (exactStep : ∀ w z, update (pairWords w z) = advance r w z)
    (w : Word) {limit : Nat} (room : ∀ z, Path r w z → (packet w z).length ≤ limit) :
    Cycle.Trace (pass update) limit (packet w (initialCode r w)) (Binary.run r w) := by
  obtain ⟨z,path,answer⟩ := finishes r w
  suffices ∀ x y, Reach (fun a b => advance r w a = b) x y →
      Path r w x → readAnswer w y = some (Binary.run r w) →
      Cycle.Trace (pass update) limit (packet w x) (Binary.run r w) from
    this _ _ path (.refl _) answer
  intro x y p
  induction p with
  | refl x =>
    exact fun path stop => .finish (room x path) (finish stop)
  | @step x y z edge _ ih =>
    intro path stop
    cases check : readAnswer w x with
    | some b =>
      have same := Execution.correct path check
      subst b
      exact .finish (room x path) (finish check)
    | none =>
      refine .next (room x path) ?_ (ih (Reach.trans path (.single edge)) stop)
      change pass update (packet w x) = packet w y
      rw [forward exactStep check,edge]

theorem membership (fast : PolyTime update)
    (exactStep : ∀ w z, update (pairWords w z) = advance r w z) :
    TapeSpace.InPSPACE (Binary.language r) := by
  obtain ⟨p,poly,room⟩ := packet_size r
  exact Cycle.space (L := Binary.run r) (boot r) (pass_poly fast) poly
    (fun w => trace exactStep w (room w))

end Bridge.PassSearch

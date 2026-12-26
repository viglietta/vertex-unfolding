import Blooming.SearchDriver

namespace Bloom.Search.Binary.Driver
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open Bridge.GateInit

variable {m : Mode}

structure Routines (P : Service m) : Prop where
  beginState : PolyTime start
  finalBit : PolyTime (fun p => (output (firstWord p) (secondWord p)).toList)
  issue : PolyTime (fun p => P.prompt (firstWord p) (secondWord p))
  resume : ∀ b, PolyTime (fun p => next m (firstWord p) (secondWord p) b)

variable (P : Service m)

theorem boot_time (h : Routines P) : PolyTime boot :=
  cat_poly (const_poly [false,false]) (pair_poly polyTime_id h.beginState)

def outside (P : Service m) (p : Word) :=
  let w := firstWord p
  let z := secondWord p
  match output w z with
  | some b => [true,b]
  | none => inner w z (P.init (P.prompt w z))

theorem outside_time (h : Routines P) : PolyTime (outside P) := by
  have beginQuery := cat_poly (const_poly [false,true])
    (pair_poly (pair_poly firstWord_polyTime secondWord_polyTime) (P.init_time.comp h.issue))
  have done := cat_poly (const_poly [true]) h.finalBit
  refine polyTime_congr (fun p => ?_)
    (cond_poly (eq_poly h.finalBit (const_poly [])) beginQuery done)
  simp only [outside,Function.comp_def]
  cases output (firstWord p) (secondWord p) <;> rfl

def inside (P : Service m) (p : Word) :=
  let pair := firstWord p
  let w := firstWord pair
  let z := secondWord pair
  let v := P.update (secondWord p)
  if v.headD false then outer w (next m w z (v[1]?.getD false))
  else inner w z v

theorem inside_time (h : Routines P) : PolyTime (inside P) := by
  have w := firstWord_polyTime.comp firstWord_polyTime
  have z := secondWord_polyTime.comp firstWord_polyTime
  have v := P.step_time.comp secondWord_polyTime
  have pending := cat_poly (const_poly [false,true]) (pair_poly (pair_poly w z) v)
  have result := cond_poly (drop_poly v (const_poly [false]))
    ((h.resume true).comp firstWord_polyTime)
    ((h.resume false).comp firstWord_polyTime)
  have resumeTime := cat_poly (const_poly [false,false]) (pair_poly w result)
  refine polyTime_congr (fun p => ?_) (cond_poly v resumeTime pending)
  simp only [inside,Function.comp_def]
  cases P.update (secondWord p) with
  | nil => rfl
  | cons b bs =>
    cases b
    · rfl
    cases bs with
    | nil => rfl
    | cons u _ => cases u <;> rfl

theorem step_time (h : Routines P) : PolyTime (step P) := by
  have a := drop_poly polyTime_id (const_poly [false])
  have b := drop_poly polyTime_id (const_poly [false,false])
  refine polyTime_congr (fun w => ?_)
    (cond_poly a ((inside_time P h).comp b) ((outside_time P h).comp b))
  cases w with
  | nil => rfl
  | cons _ u =>
    cases u with
    | nil => rfl
    | cons b _ => cases b <;> rfl

theorem transfer (P : Service m) (h : Routines P) : Target.Member m :=
  membership P (boot_time P h) (step_time P h)

end Bloom.Search.Binary.Driver

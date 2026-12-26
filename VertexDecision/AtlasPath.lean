import VertexDecision.FrameClock

namespace VertexDecision.Trace.Build.Atlas
open Scan Cap

variable {U V R T : Type} (p : U → V) (c : R → T)

def rekey (e : Arc U R) : Arc V T := ⟨p e.src,p e.dst,c e.tag⟩

variable [DecidableEq U] [DecidableEq V]
variable (h : Function.Injective p) (r : U)

include h in
theorem visited_rekey (l : State U R) (v : U) :
    visited (p r) (l.map (rekey p c)) (p v) = visited r l v := by
  induction l with
  | nil => simp [visited,h.eq_iff]
  | cons e l ih =>
    simp only [List.map_cons,visited,List.any_cons,rekey,h.eq_iff] at *
    rw [Bool.or_left_comm,ih,Bool.or_left_comm]

include h in
theorem usable_rekey (l : State U R) (e : Arc U R) :
    usable (p r) (l.map (rekey p c)) (rekey p c e) = usable r l e := by
  unfold usable
  simp only [rekey]
  exact congrArg₂ (· && ·) (visited_rekey p c h r _ _)
    (congrArg Bool.not (visited_rekey p c h r _ _))

include h in
theorem pick_rekey (l es : State U R) :
    (es.map (rekey p c)).find? (usable (p r) (l.map (rekey p c))) =
      (es.find? (usable r l)).map (rekey p c) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.find?_cons,List.find?_cons,usable_rekey p c h r]
    split
    · rfl
    exact ih

include h in
theorem search_rekey (es : State U R) (k : ℕ) :
    search (p r) (es.map (rekey p c)) k = (search r es k).map (rekey p c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [search,search]
    dsimp only
    rw [ih,pick_rekey p c h r]
    cases es.find? (usable r (search r es k)) <;> rfl

def transfer (x : ℕ × U × R) := (x.1,p x.2.1,c x.2.2)

include h in
theorem read_rekey (l : State U R) (z : R) (v : U) :
    read (p r) (c z) (l.map (rekey p c)) (p v) = transfer p c (read r z l v) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons,Scan.read,Scan.read]
    by_cases g : e.dst = v
    · simp [rekey,g,transfer]
    · simp only [rekey,h.eq_iff,g,ite_false]
      exact ih

def guide (r : U) (z : R) (l : State U R) (v : U) :=
  if v = r then (0,r,z) else read r z l v

include h in
theorem guide_rekey (es : State U R) (k : ℕ) (z : R) (v : U) :
    guide (p r) (c z) (run (p r) (es.map (rekey p c)) k).1 (p v) =
      transfer p c (guide r z (search r es k) v) := by
  rw [(run_spec _ _ _).1,search_rekey p c h r]
  by_cases e : v = r
  · simp [guide,e,transfer]
  simp only [guide,h.eq_iff,e,ite_false]
  exact read_rekey p c h r _ _ _

end VertexDecision.Trace.Build.Atlas

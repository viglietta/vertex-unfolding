import Blooming.SearchEmit

namespace Bloom.Search
open Spatial
variable {n : Nat}

def query (tr : Tree n) (m : Mode) (s : Pose n) (i : Fin n) : List (Block n) :=
  (List.finRange (n+1)).flatMap fun f =>
    (List.finRange (n+1)).map fun g => branch tr m s i f g

noncomputable section
variable {r : Packet n} {D : Solid n}

def legal (D : Solid n) (m : Mode) :=
  match m with
  | .strict => D.motion.Strict
  | .weak => D.motion.Weak

def Violation (D : Solid n) (m : Mode) (s : Pose n) (i : Fin n)
    (t : Time) (p q : D.Point) : Prop :=
  fits D m p.face p.p ∧ fits D m q.face q.p ∧
    before m p.face q.face (D.motion.place (time.rest s) p) (D.motion.place (time.rest s) q) ∧
    D.motion.Touch (time.sweep s i t) p q

theorem witness_iff (D : Solid n) (m : Mode) (s : Pose n) (i : Fin n) :
    ¬ legal D m s i ↔ ∃ t p q, Violation D m s i t p q := by
  cases m
  · rw [legal,D.strict_witness]
    simp [Violation,fits,before,Motion.Touch,Solid.Point.mem]
  · rw [legal,Motion.illegal_weak]
    change (∃ t p q, D.interior p q ∧ D.motion.Touch (time.sweep s i t) p q) ↔ _
    simp [Violation,fits,before,Solid.interior,Solid.Point.mem,and_assoc,and_left_comm]

theorem decode (rep : Represents r D) {m : Mode} {s : Pose n} {i : Fin n} {f g : Face n}
    (feas : Feasible r.data (branch r.tree m s i f g)) :
    ∃ t p q, Violation D m s i t p q := by
  obtain ⟨v,hv⟩ := feas
  simp only [branch,append,interval_iff] at hv
  obtain ⟨⟨⟨ht,hn⟩,hl⟩,hr⟩ := hv
  let t : Time := ⟨eval r.data v (clock n),ht⟩
  have c := calibrate rep v hn
  have co := (links_iff rep v c s i t rfl).mp hl
  obtain ⟨⟨xf,hf⟩,⟨xg,hg⟩,sep,hit⟩ := (reading_iff v c m f g).mp hr
  let x := positions r.data v
  let p : D.Point := ⟨f,x true false f,hf.1⟩
  let q : D.Point := ⟨g,x true true g,hg.1⟩
  refine ⟨t,p,q,hf,hg,?_,?_⟩
  · change before m f g (x false false 0) (x false true 0) at sep
    rw [position_root x co false p false xf,position_root x co true q false xg] at sep
    exact sep
  · change x true false 0 = x true true 0 at hit
    rw [position_root x co false p true rfl,position_root x co true q true rfl] at hit
    exact hit

theorem encode (rep : Represents r D) {m : Mode} {s : Pose n} {i : Fin n}
    {t : Time} {p q : D.Point} (hit : Violation D m s i t p q) :
    Feasible r.data (branch r.tree m s i p.face q.face) := by
  choose x hx using fun (b l : Bool) => lift_point D (schedule s i t b) (if l then q else p)
  have co (b l) := (hx b l).1
  have left (b) : x b false p.face = p.p := (hx b false).2
  have right (b) : x b true q.face = q.p := (hx b true).2
  obtain ⟨k,hk⟩ := normalize_put rep t.val x
  let v := put t.val k x
  have c := calibrate rep v hk
  refine ⟨v,?_⟩
  simp only [branch,append,interval_iff,links_iff rep v c s i t rfl,reading_iff v c]
  refine ⟨⟨⟨t.property,hk⟩,co⟩,?_,?_,?_,?_⟩
  · exact ⟨(left false).trans (left true).symm,by
      change fits D m p.face (x true false p.face)
      rw [left]
      exact hit.1⟩
  · exact ⟨(right false).trans (right true).symm,by
      change fits D m q.face (x true true q.face)
      rw [right]
      exact hit.2.1⟩
  · change before m p.face q.face (x false false 0) (x false true 0)
    rw [position_root x co false p false (left _),position_root x co true q false (right _)]
    exact hit.2.2.1
  · change x true false 0 = x true true 0
    rw [position_root x co false p true (left _),position_root x co true q true (right _)]
    exact hit.2.2.2

def Sat (d : Table n) (qs : List (Block n)) := ∃ b ∈ qs, Feasible d b

theorem query_mem (tr : Tree n) (m : Mode) (s : Pose n) (i : Fin n) (b : Block n) :
    b ∈ query tr m s i ↔ ∃ f g, branch tr m s i f g = b := by
  simp [query]

theorem illegal_iff_exists_reals (rep : Represents r D)
    (m : Mode) (s : Pose n) (i : Fin n) :
    ¬ legal D m s i ↔ Sat r.data (query r.tree m s i) := by
  rw [witness_iff]
  constructor
  · rintro ⟨t,p,q,h⟩
    exact ⟨_,(query_mem ..).mpr ⟨p.face,q.face,rfl⟩,encode rep h⟩
  · rintro ⟨b,hb,h⟩
    obtain ⟨_,_,rfl⟩ := (query_mem ..).mp hb
    exact decode rep h

end
end Bloom.Search

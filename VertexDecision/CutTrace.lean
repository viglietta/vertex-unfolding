import VertexDecision.RoofRun

namespace VertexDecision.Cap.Patch.Select
open DiskSection

def candidates (a b : ℚ) (xs : List ℚ) (i : Fin (xs.length+1)) :=
  let p := lerp a b ⟨_,i⟩
  xs.map (fun q => decide (p ≠ q))

def probes (a b : ℚ) (xs : List ℚ) :=
  (List.finRange (xs.length+1)).flatMap (candidates a b xs)

def metered (a b : ℚ) (xs : List ℚ) : Cut × ℕ :=
  let t := Alg.first (fun i : Fin (xs.length+1) => (candidates a b xs i).all id)
  (⟨_,t⟩,(probes a b xs).length)

theorem measured (a b : ℚ) (xs : List ℚ) :
    (metered a b xs).1 = fresh a b xs := by
  have v : (fun i : Fin (xs.length+1) => (candidates a b xs i).all id) =
      (fun i : Fin (xs.length+1) => decide (lerp a b ⟨_,i⟩ ∉ xs)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,candidates,List.mem_map,id_eq,decide_eq_true_eq]
    constructor
    · intro good bad
      have h := good false ⟨_,bad,decide_eq_false (not_not.mpr rfl)⟩
      exact Bool.false_ne_true h
    rintro h _ ⟨q,w,rfl⟩
    exact decide_eq_true (fun e => h (e.symm ▸ w))
  simp only [metered,fresh,v]

theorem metered_size (a b : ℚ) (xs : List ℚ) :
    (metered a b xs).2 = (xs.length+1)*xs.length := by
  have l (l : List (Fin (xs.length+1))) :
      (l.flatMap (candidates a b xs)).length = l.length*xs.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,add_comm]
      simp [candidates]
  exact (l (List.finRange _)).trans (by simp)

variable (f : Input) (S : List ℚ)

def Input.trace : Script × ℕ :=
  let s := metered f.a f.b [f.c]
  let t := metered (lerp f.a f.b s.1) f.c (f.a::f.b::f.c::S)
  let D := lerp (lerp f.a f.b s.1) f.c t.1
  let w := metered D f.c (D::f.a::f.b::f.c::S)
  let W := if f.mixed then D else lerp D f.c w.1
  let z := metered W f.c (W::D::S)
  let Z := if f.mixed then D else lerp W f.c z.1
  let u := metered D f.a (W::Z::S)
  let U := lerp D f.a u.1
  let v := metered D f.b (W::U::Z::S)
  let V := lerp D f.b v.1
  let x := metered W U (V::U::Z::S)
  let X := lerp W U x.1
  let y := metered W V (X::V::U::Z::S)
  (⟨s.1,t.1,u.1,v.1,w.1,x.1,y.1,z.1⟩,s.2+t.2+u.2+v.2+w.2+x.2+y.2+z.2)

theorem Input.trace_ok : (f.trace S).1 = f.run S := by
  simp only [Input.trace,measured,Input.run,Input.sideCut]

theorem Input.trace_size : (f.trace S).2 ≤ 8*(S.length+5)^2 := by
  simp only [Input.trace,metered_size,List.length_cons,List.length_nil]
  nlinarith [Nat.zero_le S.length]

variable {I : Type} [DecidableEq I] (F : I → Input)

def timed : List I → (I → Script) × ℕ
  | [] => (fun i => (F i).run S,0)
  | i::steps =>
    let p := timed steps
    let a := (F i).trace (banned F S steps p.1)
    (Function.update p.1 i a.1,p.2+a.2)

theorem timed_ok (steps : List I) : (timed S F steps).1 = batch F S steps := by
  induction steps with
  | nil => rfl
  | cons i t ih => simp only [timed,ih,Input.trace_ok,batch]

theorem timed_size (steps : List I) :
    (timed S F steps).2 ≤ steps.length*(8*(S.length+5*steps.length)^2) := by
  induction steps with
  | nil => simp [timed]
  | cons i t ih =>
    let p := (timed S F t).1
    have x := (F i).trace_size (banned F S t p)
    rw [banned_length] at x
    rw [List.length_cons,Nat.succ_mul]
    rw [show S.length+5*t.length+5 = S.length+5*(t.length+1) by omega] at x
    exact Nat.add_le_add (ih.trans (by gcongr;omega)) x

end VertexDecision.Cap.Patch.Select

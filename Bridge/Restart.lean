import Bridge.TapePeak
import SingleCut.Walk

namespace Bridge.Restart

open Complexity SingleCut

def copy (t : Tape) := t.write t.read
def answer : Symbol → Bool
  | .bit b => b
  | .blank | .sep => false

def loop (D : Machine) : Machine where
  states := D.states
  start := D.start
  code q s := match D.code q s with
    | .step a d u => .step a d u
    | .halt false => .step s .stay D.start
    | .halt true => .halt (answer s)

theorem run_pass (D : Machine) (n : Nat) (q : Fin (D.states+1)) (t : Tape)
    {b : Bool} {u : Tape} (pass : run D n ⟨q,t⟩ = some (b,u)) (fuel : Nat)
    (res : Bool × Tape)
    (post : if b then (answer u.read,u) = res else
      run (loop D) fuel ⟨D.start,copy u⟩ = some res) :
    run (loop D) (n+fuel) ⟨q,t⟩ = some res := by
  induction n generalizing q t with
  | zero => simp [run] at pass
  | succ n ih =>
    rw [Nat.succ_add,run]
    rw [run] at pass
    cases code : D.code q t.read with
    | halt v =>
      simp only [code,Option.some.injEq,Prod.mk.injEq] at pass
      obtain ⟨rfl,rfl⟩ := pass
      cases v with
      | false =>
        change run (loop D) fuel ⟨D.start,copy t⟩ = some res at post
        have more := run_add (loop D) fuel n _ _ post
        rw [Nat.add_comm fuel n] at more
        simpa only [loop,code,copy,Tape.move] using more
      | true =>
        change (answer t.read,t) = res at post
        subst res
        simp only [loop,code]
    | step a d p =>
      simp only [code] at pass
      simpa only [loop,code] using ih p ((t.write a).move d) pass

def Stored (w v : Word) (t : Tape) : Prop :=
  ∃ left right, t.left = List.replicate left .blank ∧
    t.right = .sep :: ((pairWords w v).map Symbol.bit ++ List.replicate right .blank)

structure Passes (init : Word → Word) (next : Word → Word → Word)
    (stop : Word → Word → Option Bool) where
  D : Machine
  p : Nat → Nat
  polynomial : PolynomialBound p
  ready : Word → Word → Tape → Prop
  capacity : ∀ w v t, ready w v t → Stored w v t ∧ t.size ≤ p w.length
  setup : ∀ w, ∃ n t, n ≤ p w.length ∧ runInput D n w = some (false,t) ∧
    ready w (init w) (copy t)
  update : ∀ w v t, ready w v t → next w v ≠ v →
    ∃ n u, n ≤ p w.length ∧ run D n ⟨D.start,t⟩ = some (false,u) ∧
      ready w (next w v) (copy u)
  finish : ∀ w v t b, ready w v t → stop w v = some b →
    ∃ n u, n ≤ p w.length ∧ run D n ⟨D.start,t⟩ = some (true,u) ∧ answer u.read = b

variable {init : Word → Word} {next : Word → Word → Word} {stop : Word → Word → Option Bool}

theorem Passes.trace (P : Passes init next stop) (w : Word) {v z : Word} {b : Bool}
    (path : Reach (fun x y => next w x = y) v z) (endAt : stop w z = some b)
    (t : Tape) (stored : P.ready w v t) :
    ∃ n u, run (loop P.D) n ⟨P.D.start,t⟩ = some (b,u) ∧ u.size ≤ 3 * P.p w.length := by
  induction path generalizing t with
  | refl x =>
    have fits := (P.capacity w x t stored).2
    obtain ⟨n,u,short,pass,ans⟩ := P.finish w x t b stored endAt
    have size := run_size_le P.D n ⟨P.D.start,t⟩ _ pass
    change u.size ≤ t.size + 2*n at size
    exact ⟨n+0,u,run_pass _ _ _ _ pass 0 _ (by simp [ans]),by omega⟩
  | @step x y z move _ ih =>
    change next w x = y at move
    subst y
    by_cases eq : next w x = x
    · exact ih endAt t (by rw [eq]; exact stored)
    obtain ⟨n,u,_,pass,save⟩ := P.update w x t stored eq
    obtain ⟨k,out,ok,hout⟩ := ih endAt (copy u) save
    exact ⟨n+k,out,run_pass _ _ _ _ pass k _ ok,hout⟩

theorem Passes.compute (P : Passes init next stop) {f : Word → Bool}
    (correct : ∀ w, ∃ z, Reach (fun x y => next w x = y) (init w) z ∧ stop w z = some (f w))
    (w : Word) :
    ∃ n u, runInput (loop P.D) n w = some (f w,u) ∧ u.size ≤ 3 * P.p w.length := by
  obtain ⟨z,path,last⟩ := correct w
  obtain ⟨n,t,_,setup,save⟩ := P.setup w
  obtain ⟨k,u,ok,hu⟩ := P.trace w path last _ save
  unfold runInput initial at setup ⊢
  exact ⟨n+k,u,run_pass _ _ _ _ setup k _ ok,hu⟩

theorem Passes.space (P : Passes init next stop) {f : Word → Bool}
    (correct : ∀ w, ∃ z, Reach (fun x y => next w x = y) (init w) z ∧ stop w z = some (f w)) :
    TapeSpace.InPSPACE (fun w => f w = true) := by
  refine ⟨loop P.D,(TapeSpace.final_iff _).mpr ?_,?_⟩
  · refine ⟨fun n => 3*P.p n,(PolynomialBound.constant 3).mul P.polynomial,?_⟩
    intro w
    obtain ⟨n,t,h,bound⟩ := P.compute correct w
    exact ⟨n,_,t,h,bound⟩
  · intro w
    obtain ⟨_,_,h,_⟩ := P.compute correct w
    exact (TapeSpace.result h).symm

end Bridge.Restart

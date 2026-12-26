import VertexDecision.CutBits

namespace VertexDecision.Cap.Patch.Select
open Flare

variable {m n : ℕ}

def trialSize (n m : ℕ) (a b : ℚ) :=
  ∀ t : Cut, t.n+1 ≤ m → SmallRat n (lerp a b t:ℝ)

theorem trialSize.of {i j : ℕ} {a b : ℚ} (x : SmallRat i (a:ℝ)) (y : SmallRat j (b:ℝ))
    (h : i+j+2*m+2 ≤ n) : trialSize n m a b := by
  intro t ht
  exact (lerp_size (u:=t) x y ((testDepth_cost t.i).mono ht)).mono h

def Input.scanned (f : Input) (p : Script) (n m : ℕ) :=
    trialSize n m f.a f.b ∧ trialSize n m (lerp f.a f.b p.side) f.c ∧
    trialSize n m (f.d p) f.c ∧ trialSize n m (f.w p) f.c ∧
    trialSize n m (f.d p) f.a ∧ trialSize n m (f.d p) f.b ∧
    trialSize n m (f.w p) (f.u p) ∧ trialSize n m (f.w p) (f.v p)

theorem Input.Fits.scanned {f : Input} {p : Script} (g : f.Fits n)
    (k : Profile.Cost m p.read) :
    f.scanned p (8*n+14*m+14) m :=
  ⟨.of g.a g.b (by omega),.of (lerp_size (u:=p.side) g.a g.b k.side) g.c (by omega),
    .of (g.d k) g.c (by omega),.of (g.w k) g.c (by omega),.of (g.d k) g.a (by omega),
    .of (g.d k) g.b (by omega),.of (g.w k) (g.left k) (by omega),.of (g.w k) (g.v k) (by omega)⟩

variable {I : Type} [DecidableEq I] (F : I → Input) (S : List ℚ)

theorem batch_cost (steps : List I) (i : I) :
    Profile.Cost (S.length+5*steps.length+6) (batch F S steps i).read := by
  induction steps with
  | nil => simpa [batch] using (F i).run_cost S
  | cons j t ih =>
    rw [batch]
    by_cases eq : i = j
    · subst j
      rw [Function.update_self]
      apply ((F i).run_cost _).mono
      rw [banned_length,List.length_cons]
      omega
    rw [Function.update_of_ne eq]
    exact ih.mono (by rw [List.length_cons];omega)

theorem scan_bound (fits : ∀ i, (F i).Fits n) (small : ∀ t ∈ S, SmallRat n (t:ℝ))
    (steps : List I) (i : I) :
    let previous := batch F S steps
    let excludes := banned F S steps previous
    let m := S.length+5*steps.length+6
    (∀ y ∈ excludes, SmallRat (8*n+14*m+14) (y:ℝ)) ∧
      (F i).scanned ((F i).run excludes) (8*n+14*m+14) m := by
  intro previous excludes m
  constructor
  · intro y h
    rcases List.mem_append.mp h with old|new
    · exact (small _ old).mono (by omega)
    obtain ⟨c,e,w⟩ := List.mem_flatMap.mp new
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp w
    exact (fits c).mark (p:=previous c) (batch_cost F S steps c) j
  apply (fits i).scanned
  have h : excludes.length+6 = m := by rw [show excludes.length = _ from banned_length _ _ _ _]
  exact h ▸ (F i).run_cost excludes

end VertexDecision.Cap.Patch.Select

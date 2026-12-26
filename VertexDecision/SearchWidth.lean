import VertexDecision.CenterWidth

noncomputable section
namespace VertexDecision.Cap.Patch.Select
open DiskSection.Alg Flare

def segmentPeak (n m : ℕ) (a b : ℚ) :=
  ∀ t : Cut, t.n+1 ≤ m → within n (Meter.candidate a b t)

def Input.arithmetic (f : Input) (s : Script) (n m : ℕ) :=
  segmentPeak n m f.a f.b ∧ segmentPeak n m (lerp f.a f.b s.side) f.c ∧
  segmentPeak n m (f.d s) f.c ∧ segmentPeak n m (f.w s) f.c ∧
  segmentPeak n m (f.d s) f.a ∧ segmentPeak n m (f.d s) f.b ∧
  segmentPeak n m (f.w s) (f.u s) ∧ segmentPeak n m (f.w s) (f.v s)

variable {n m : ℕ}

theorem at_trials {a b : ℚ} (x : SmallRat n (a:ℝ)) (y : SmallRat n (b:ℝ)) (h : m ≤ n) :
    segmentPeak n m a b := fun _ e => candidate_bound x y _ (by omega)

theorem Input.scanned.arithmetic {a : Input} {s : List ℚ}
    (y : a.Fits n) (len : s.length+6 = m) (lim : m ≤ n)
    (g : a.scanned (a.run s) n m) : a.arithmetic (a.run s) n m := by
  let j := a.run s
  have e : j.limit (s.length+5) := by
    simp only [j,Script.limit,Input.run,Input.sideCut,fresh,List.length_cons,List.length_nil]
    omega
  have q : SmallRat n (lerp a.a a.b j.side:ℝ) := g.1 j.side (by unfold Script.limit at e;omega)
  have d : SmallRat n (a.d j:ℝ) := g.2.1 j.toward (by unfold Script.limit at e;omega)
  have w : SmallRat n (a.w j:ℝ) := by
    unfold Input.w
    split
    · exact d
    exact g.2.2.1 j.w (by unfold Script.limit at e;omega)
  have u : SmallRat n (a.u j:ℝ) := g.2.2.2.2.1 j.u (by unfold Script.limit at e;omega)
  have v : SmallRat n (a.v j:ℝ) := g.2.2.2.2.2.1 j.v (by unfold Script.limit at e;omega)
  exact ⟨at_trials y.a y.b lim,at_trials q y.c lim,at_trials d y.c lim,at_trials w y.c lim,
    at_trials d y.a lim,at_trials d y.b lim,at_trials w u lim,at_trials w v lim⟩

variable {V T P I J : Type} {k p levels : ℕ} [DecidableEq I]
    {q : Recipe V T P I k} {u v : Header V T P} {fixed : J → Cap.Triangle V T P}
    {depth : ℚ} (h : TraceSize q u v fixed p levels depth n)
include h

theorem TraceSize.search_peaks (o : I → Bool) (s : List I) (l : s.length ≤ q.steps.length)
    (i : I) :
    let F := q.extract p o
    let B := q.reserved p
    let a := banned F B s (batch F B s)
    let m := B.length+5*s.length+6
    (F i).arithmetic ((F i).run a) n m := by
  have z := h.searches o s l i
  have c (v) : SmallRat n (q.atX p v:ℝ) := by
    rcases v with t|⟨_,(a|b)|e⟩
    · exact (h.origin _).1
    · exact (h.centers _).1
    · exact (h.origin _).1
    exact (h.origin _).1
  have x : (q.extract p o i).Fits n := by
    unfold Recipe.extract
    dsimp only
    split <;> exact ⟨c _,c _,c _⟩
  exact z.2.2.arithmetic x (by rw [banned_length]) z.1

end VertexDecision.Cap.Patch.Select

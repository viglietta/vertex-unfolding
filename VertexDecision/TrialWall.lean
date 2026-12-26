import VertexDecision.TrialChart

namespace VertexDecision.DiskSection.Alg
open Flare Flare.Sections

noncomputable def plane (a b : V3) (u v : ℝ) : Form :=
  let t := -(u*(b.2.1-a.2.1)+v*(b.2.2-a.2.2))
  let y := u*(b.1-a.1)
  let z := v*(b.1-a.1)
  ⟨t,y,z,-t*a.1-y*a.2.1-z*a.2.2⟩

noncomputable def delta (a b x : V3) :=
  (b.1-a.1)*(x.2.2-a.2.2)-(b.2.2-a.2.2)*(x.1-a.1)

theorem plane_eval (a b x : V3) (u v : ℝ) :
    (plane a b u v).atPt x = u*Separation.orient a b x+v*delta a b x := by
  unfold plane Separation.orient delta
  simp only [Form.atPt]
  ring

theorem plane_nonzero {a b : V3} {u v : ℝ} (h : b.1 ≠ a.1) (s : u ≠ 0 ∨ v ≠ 0) :
    ∃ x, (plane a b u v).atPt x ≠ 0 := by
  rcases s with e|e
  · refine ⟨(a.1,a.2.1+1,a.2.2),?_⟩
    simpa [plane_eval,Separation.orient,delta] using mul_ne_zero e (sub_ne_zero.mpr h)
  · refine ⟨(a.1,a.2.1,a.2.2+1),?_⟩
    simpa [plane_eval,Separation.orient,delta] using mul_ne_zero e (sub_ne_zero.mpr h)

theorem cross_zero {a b x y : V3} {wall : Set V3} (h : b.1 ≠ a.1)
    (ha : a ∈ wall) (hb : b ∈ wall) (hx : x ∈ wall) (hy : y ∈ wall)
    (ok : Separation.FlatFace wall) :
    delta a b x * Separation.orient a b y - Separation.orient a b x * delta a b y = 0 := by
  obtain ⟨l,hl,w,ne⟩ := ok
  have e (z : V3) :
      (b.1-a.1)*l.atPt z = l.b*Separation.orient a b z+l.c*delta a b z := by
    have u := hl a ha
    have v := hl b hb
    unfold Separation.orient delta
    simp only [Form.atPt] at u v ⊢
    linear_combination (b.1-z.1)*u + (z.1-a.1)*v
  have m := e x
  have n := e y
  rw [hl x hx,mul_zero] at m
  rw [hl y hy,mul_zero] at n
  by_cases z : l.b = 0
  · have nz : l.c ≠ 0 := by
      intro t
      have r := e w
      rw [z,t,zero_mul,zero_mul,zero_add] at r
      exact (mul_ne_zero (sub_ne_zero.mpr h) ne) r
    apply mul_left_cancel₀ nz
    linear_combination Separation.orient a b x * n - Separation.orient a b y * m
  · apply mul_left_cancel₀ z
    linear_combination delta a b y * m - delta a b x * n

def weight (a b : T) (xs : List P) : Q × Q :=
  match xs.find? (fun x => (orient a b (read x)).nz) with
  | some z => (rise a b (read z),Q.read 0-orient a b (read z))
  | none => (Q.read 1,Q.read 0)

noncomputable def supporting (a b : T) (xs : List P) : Form :=
  plane (real a) (real b) (weight a b xs).1.real (weight a b xs).2.real

def detect (a b : T) (xs : List P) (x : T) :=
  let w := weight a b xs
  w.1*orient a b x+w.2*rise a b x

@[simp] theorem orient_real (a b x : T) :
    (orient a b x).real = Separation.orient (real a) (real b) (real x) := by
  simp only [orient,Q.sub,Q.mul,Separation.orient,real]

@[simp] theorem rise_real (a b x : T) :
    (rise a b x).real = delta (real a) (real b) (real x) := by
  simp only [rise,Q.sub,Q.mul,delta,real]

theorem detect_eq (a b x : T) (xs : List P) :
    (detect a b xs x).real = (supporting a b xs).atPt (real x) := by
  simp only [detect,Q.add,Q.mul,orient_real,rise_real,supporting,plane_eval]

def presents (xs : List P) (wall : V3 → Prop) :=
  ∀ x, wall x ↔ ∃ a ∈ xs, embed a = x

theorem supporting_ok {a b : T} {xs : List P} {wall : V3 → Prop}
    (h : (real b).1 ≠ (real a).1)
    (ha : wall (real a)) (hb : wall (real b)) (ok : Separation.FlatFace {x | wall x})
    (asList : presents xs wall) :
    (∀ x, wall x → (supporting a b xs).atPt x = 0) ∧
      ∃ p, (supporting a b xs).atPt p ≠ 0 := by
  let test (x : P) := (orient a b (read x)).nz
  cases res : xs.find? test with
  | some z =>
    have pick := List.find?_some res
    have nz := (Q.nz_iff _).mp pick
    have mem : z ∈ xs := List.mem_of_find?_eq_some res
    have win := (asList (embed z)).mpr ⟨z,mem,rfl⟩
    change (orient a b (read z)).nz = true at pick
    have eq : weight a b xs = (rise a b (read z),Q.read 0-orient a b (read z)) := by
      unfold weight
      unfold test at res
      rw [res]
    unfold supporting
    rw [eq]
    constructor
    · intro y hy
      simp only [plane_eval,Q.sub,Q.reading,Rat.cast_zero,zero_sub,rise_real,orient_real,
        real_read,neg_mul,← sub_eq_add_neg]
      exact cross_zero h ha hb win hy ok
    · apply plane_nonzero h
      right
      simpa only [Q.sub,Q.reading,Rat.cast_zero,zero_sub,neg_ne_zero] using nz
  | none =>
    have zero (x) (hx : x ∈ xs) : Separation.orient (real a) (real b) (embed x) = 0 := by
      by_contra e
      have a := List.find?_eq_none.mp res x hx
      simp [test,e] at a
    have eq : weight a b xs = (Q.read 1,Q.read 0) := by
      unfold weight
      unfold test at res
      rw [res]
    unfold supporting
    rw [eq]
    refine ⟨?_,plane_nonzero h (.inl (by simp))⟩
    intro x hx
    obtain ⟨t,ht,rfl⟩ := (asList x).mp hx
    simp [plane_eval,zero _ ht]

end VertexDecision.DiskSection.Alg

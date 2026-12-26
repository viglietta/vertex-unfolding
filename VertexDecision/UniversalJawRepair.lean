import VertexDecision.TenEndAll

noncomputable section
namespace VertexDecision.Universal.Jaw
open Flare Ten.End

def rise : ℝ := 1000001/1000000
def lip : ℝ := 23/8-1/10000000000

def lower (d : ℝ) (left : Bool) :=
  if left then jawR d rise lip else jawL d rise lip

def outline (d δ : ℝ) (left : Bool) :=
  shape d δ (lower d left) (if left then lowerR else lowerL)

def upper (d δ : ℝ) (left : Bool) :=
  shape d δ (if left then upperR d else upperL d) pointed

def tip (left : Bool) : Fin 10 := if left then 7 else 6

def fromBoard (left : Bool) (p : V2) : V2 :=
  if left then (-p.2,23/8+p.1) else (p.2,23/8-p.1)

def toBoard (left : Bool) (p : V2) : V2 :=
  if left then (p.2-23/8,-p.1) else (23/8-p.2,p.1)

theorem inverse (left : Bool) (p : V2) : toBoard left (fromBoard left p) = p := by
  cases left <;> apply Prod.ext <;> simp [toBoard,fromBoard]

theorem direct (left : Bool) (p x y : V2) :
    Plane.det (toBoard left x-toBoard left p) (toBoard left y-toBoard left p) =
      Plane.det (x-p) (y-p) := by
  cases left <;> simp [Plane.det,toBoard] <;> ring

theorem distance (left : Bool) (p x : V2) :
    sq2 (toBoard left x-toBoard left p) = sq2 (x-p) := by
  cases left <;> simp [sq2,dot2,toBoard] <;> ring

variable {d δ : ℝ}

private theorem support {m : ℕ} [NeZero m] {f : Fin m → V2} (h : Strict f)
    (i : Fin m) (x : V2) (hx : x ∈ body f) :
    0 ≤ Plane.det (f (i+1)-f i) (x-f i) := by
  let u : V2 := ((f i).2-(f (i+1)).2,(f (i+1)).1-(f i).1)
  have eq (z : V2) : Plane.det (f (i+1)-f i) (z-f i) = dot2 u z - dot2 u (f i) := by
    simp [Plane.det,dot2,u]; ring
  have lin : IsLinearMap ℝ (dot2 u) := by
    constructor <;> intros <;> simp [dot2] <;> ring
  have cut : body f ⊆ {z | dot2 u (f i) ≤ dot2 u z} := by
    apply convexHull_min _ (convex_halfSpace_ge lin _)
    rintro _ ⟨j,rfl⟩
    change dot2 u _ ≤ dot2 u _
    rw [← sub_nonneg,← eq]
    by_cases e : i = j
    · subst j; simp [Plane.det]
    by_cases k : i+1 = j
    · subst j; simp [Plane.det,mul_comm]
    exact (h.turns i j e k).le
  rw [eq]
  exact sub_nonneg.mpr (cut hx)

def previous (d δ : ℝ) (left : Bool) :=
  if left then shape d δ (fixedR d) lowerR else shape d δ (fixedL d) lowerL

theorem outside (a : Range d δ) (left : Bool) :
    fromBoard left (if left then (-1/10000000,1) else (1/10000000,1)) ∉
    body (previous d δ left) := by
  intro h
  have y := mul_nonneg a.bend_pos.le a.pos.le
  cases left
  · have g := support (pointed_strict a).2.2.2.2.1 4 _ h
    norm_num [Plane.det,fromBoard,shape,expand,fixedL,jawL,front,lowerL,frac,bend,Fin.reduceAdd] at g
    linarith only [g,a.bend_hi,y]
  have g := support (pointed_strict a).2.2.2.1 8 _ h
  norm_num [Plane.det,fromBoard,shape,expand,fixedR,jawR,front,lowerR,frac,bend,Fin.reduceAdd] at g
  linarith only [g,a.bend_hi,y]

end VertexDecision.Universal.Jaw

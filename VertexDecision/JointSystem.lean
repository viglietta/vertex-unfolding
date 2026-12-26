import VertexDecision.Receiver
import VertexDecision.TenRows
import VertexDecision.DistancePrecision

noncomputable section
namespace VertexDecision.Ten
open Branches RealSystem RealSystem.Distance ETR Flare

abbrev Table (A : Type) := Bool → Bool → A

def rotate (p : Table ℝ) (f : Bool) (t : Turn) : Table ℝ :=
  fun i j =>
    if j then t.c * p i true - t.s * p i false
    else (if f then -1 else 1) * (t.c * p i false + t.s * p i true)

def Coupled (m : ℕ) (p q : Table ℝ) : Prop :=
  (∀ i, (p i false)^2+(p i true)^2 = 1) ∧
  ∃ (a b : ℕ → Turn) (f g : ℕ → Bool) (S T : ℕ → Set V2) (L r v : ℝ) (flip : Bool) (t : Turn),
    10000 ≤ L ∧ FreeRow a f S m L r ∧ FreeRow b g T m L v ∧
    Profile L r v flip (a (m+2)) (b (m+2)) t ∧ q = rotate p flip t

theorem Coupled.close {m : ℕ} {p q : Table ℝ} (h : Coupled m p q) (i j : Bool) :
    9 * |q i j - p i j| < accuracy (m+3) := by
  obtain ⟨norm,a,b,f,g,S,T,L,r,v,flip,t,big,u,w,pr,rfl⟩ := h
  have mt : Mounted m flip t := ⟨a,b,L,r,v,big,u.series,w.series,pr⟩
  obtain ⟨rfl,err⟩ := mt.precise
  have s : |p i false| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [norm i,sq_nonneg (p i true)]
  have r : |p i true| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [norm i,sq_nonneg (p i false)]
  cases j
  · rw [show rotate p false t i false - p i false =
      (t.c-1)*p i false + t.s*p i true by simp [rotate]; ring]
    exact err _ _ s r
  rw [show rotate p false t i true - p i true =
      (t.c-1)*p i true + t.s*(-p i false) by simp [rotate]; ring]
  exact err _ _ r (by simpa using s)

variable {A J : Type} {m : ℕ}

def read (x : A → ℝ) (p : Table A) : Table ℝ := fun i j => x (p i j)

def comparisons (js : List J) (p q : J → Table A) : List (A × A) :=
  js.flatMap fun u => [false,true].flatMap fun i =>
    [false,true].map fun j => (q u i j, p u i j)

theorem comparisons_length (js : List J) (p q : J → Table A) :
    (comparisons js p q).length = 4*js.length := by
  induction js with
  | nil => rfl
  | cons _ _ ih => simp [comparisons] at ih ⊢; omega

theorem comparisons_iff (js : List J) (p q : J → Table A) (R : A → A → Prop) :
    (∀ k ∈ comparisons js p q, R k.1 k.2) ↔
    (∀ u ∈ js, ∀ i j, R (q u i j) (p u i j)) := by
  have all : ∀ b : Bool, b ∈ [false,true] := by decide
  simp only [comparisons,List.forall_mem_flatMap,List.forall_mem_map,all,true_implies]

variable [Fintype A] {x : A → ℝ} {l b : ℕ}

theorem synchronize (t : Formula A) (weak : Circuit.Weak t) (ok : Circuit.bits l t)
    (yes : t.eval x) (bound : Bounded x (2^b))
    (js : List J) (p q : J → Table A)
    (size : precision (Fintype.card A) t.size l b (4*js.length) ≤ m+3)
    (arms : ∀ u ∈ js, Coupled m (read x (p u)) (read x (q u))) :
    ∃ y, t.eval y ∧ ∀ u ∈ js, read y (q u) = read y (p u) := by
  have len : precision (Fintype.card A) t.size l b (comparisons js p q).length ≤ m+3 := by
    rwa [comparisons_length]
  have near : ∀ k ∈ comparisons js p q, |x k.1 - x k.2| ≤ accuracy (m+3) := by
    refine (comparisons_iff js p q (fun a d => |x a - x d| ≤ accuracy (m+3))).mpr ?_
    intro u hu i j
    have h := (arms u hu).close i j
    unfold read at h
    linarith only [h,abs_nonneg (x (q u i j) - x (p u i j))]
  obtain ⟨y,e,h⟩ := exact_from_weak t weak ok yes bound _ len near
  have matchall := (comparisons_iff js p q (fun a d => y a = y d)).mp h
  exact ⟨y,e,fun u hu => funext fun i => funext (matchall u hu i)⟩

end VertexDecision.Ten

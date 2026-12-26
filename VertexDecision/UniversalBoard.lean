import VertexDecision.UniversalScreen

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build Lock Lock.Plate ETR
open scoped Classical

abbrev Key (F : Type) := F ⊕ (F × Bool) ⊕ (F × F)
abbrev Name (F : Type) := Key F × Bool
abbrev Scalar (F : Type) := Term (Name F)
abbrev Test (F : Type) := Formula (Name F)

variable {F : Type}

def axis (i : F) (a : Bool) : Key F := .inr (.inl (i,a))
def normal (i j : F) : Key F := .inr (.inr (i,j))

def extract (x : Name F → ℝ) (k : Key F) : V2 := (x (k,false),x (k,true))

def entry (i : F) : Ten.Table (Name F) := fun b a => (axis i a,b)

def proj (i : F) (p : XY) (b : Bool) : Scalar F :=
  .add (.var (.inl i,b)) (.add (.mul (.int p.1) (.var (axis i false,b)))
    (.mul (.int p.2) (.var (axis i true,b))))

def product (u v : Key F) : Scalar F :=
  .add (.mul (.var (u,false)) (.var (v,false))) (.mul (.var (u,true)) (.var (v,true)))

def score (n : Key F) (i : F) (p : XY) : Scalar F :=
  .add (.mul (.var (n,false)) (proj i p false)) (.mul (.var (n,true)) (proj i p true))

def axes (i : F) : Test F :=
  .and (.eq (product (axis i false) (axis i false)) (.int 1))
    (.and (.eq (product (axis i true) (axis i true)) (.int 1))
      (.eq (product (axis i false) (axis i true)) (.int 0)))

def fixed (p : Pin F) : Test F :=
  .and (.eq (proj p.src p.left false) (proj p.dst p.right false))
    (.eq (proj p.src p.left true) (proj p.dst p.right true))

def compareAll (n : Key F) (i j : F) (a b : List XY) (same : Bool) : Test F :=
  allOf a fun p => allOf b fun q =>
    (if same then Formula.eq else Formula.le) (score n i p) (score n j q)

def apart (i j : F) (a b : List XY) : Test F :=
  let n := normal i j
  .and (.eq (product n n) (.int 1))
    (.or (compareAll n i i a a true)
      (.or (compareAll n j j b b true) (compareAll n i j a b false)))

def Board.formula (D : Board F) (fs : List F) : Test F :=
  .and (allOf fs axes) (.and (allOf D.pins fixed)
    (allOf fs fun i => allOf fs fun j =>
      if i = j then .const true else apart i j (D.corners i) (D.corners j)))

variable {x : Name F → ℝ} {M : F → Motion}

def Encodes (x : Name F → ℝ) (M : F → Motion) : Prop :=
  ∀ i, extract x (.inl i) = (M i).shift ∧
    extract x (axis i false) = (M i).u ∧ extract x (axis i true) = (M i).v

theorem axes_iff (x : Name F → ℝ) (i : F) :
    (axes i).eval x ↔ Slide.Axes (extract x (axis i false)) (extract x (axis i true)) := by
  simp only [axes,Formula.eval,product,Term.eval,Int.cast_one,Int.cast_zero]
  exact ⟨fun ⟨f,s,p⟩ => ⟨f,s,p⟩,fun ⟨f,s,p⟩ => ⟨f,s,p⟩⟩

theorem Encodes.point (e : Encodes x M) (i : F) (p : XY) :
    ((proj i p false).eval x,(proj i p true).eval x) = (M i).go (realPt p) := by
  rw [Motion.go,world,← (e i).1,← (e i).2.1,← (e i).2.2]
  rfl

theorem Encodes.pin (e : Encodes x M) (p : Pin F) :
    (fixed p).eval x ↔ (M p.src).go (realPt p.left) = (M p.dst).go (realPt p.right) := by
  rw [← e.point,← e.point,Prod.mk.injEq]
  rfl

theorem Encodes.score_eq (e : Encodes x M) (n : Key F) (i : F) (p : XY) :
    (score n i p).eval x = dot2 (extract x n) ((M i).go (realPt p)) := by
  rw [← e.point]
  rfl

theorem Encodes.tests (e : Encodes x M) (n : Key F) (i j : F) (a b : List XY)
    (s : Bool) :
    (compareAll n i j a b s).eval x ↔
      ∀ v ∈ placed (M i) a, ∀ w ∈ placed (M j) b,
        (if s then Eq else LE.le) (dot2 (extract x n) v) (dot2 (extract x n) w) := by
  cases s <;> simp only [compareAll,eval_all,placed,Set.mem_ofPred_eq,
    forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,Bool.false_eq_true,
    ite_false,ite_true,Formula.eval,e.score_eq]

theorem Encodes.apart_iff (e : Encodes x M) (i j : F) (a b : List XY) :
    (apart i j a b).eval x ↔
      screen (extract x (normal i j)) (placed (M i) a) (placed (M j) b) := by
  simp only [apart,Formula.eval,e.tests,Term.eval,Int.cast_one]
  rfl

theorem decode {D : Board F} {fs : List F} (full : ∀ i, i ∈ fs)
    (ok : (D.formula fs).eval x) : ∃ M, Encodes x M ∧ D.layout M := by
  simp only [Board.formula,Formula.eval,eval_all,axes_iff] at ok
  let M : F → Motion := fun i =>
    ⟨extract x (.inl i),extract x (axis i false),extract x (axis i true),ok.1 i (full i)⟩
  have e : Encodes x M := fun _ => ⟨rfl,rfl,rfl⟩
  refine ⟨M,e,fun p hp => (e.pin p).mp (ok.2.1 p hp),?_⟩
  intro i j ne
  have a := ok.2.2 i (full i) j (full j)
  rw [ite_eq_right ne] at a
  exact (screen_iff _ _).mpr ⟨_,(e.apart_iff _ _ _ _).mp a⟩

end VertexDecision.Universal

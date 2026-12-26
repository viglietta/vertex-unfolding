import VertexDecision.UniversalCost

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build ETR RealSystem
open scoped Classical

variable {F : Type} {D : Board F} {M : F → Motion} {x : Name F → ℝ}

def array (a : Motion) : Ten.Table ℝ :=
  fun b c => if c then (if b then a.v.2 else a.v.1) else (if b then a.u.2 else a.u.1)

theorem Encodes.matrix (e : Encodes x M) (i : F) :
    Ten.read x (entry i) = array (M i) := by
  obtain ⟨_,u,v⟩ := e i
  funext b c
  cases b <;> cases c
  · exact congrArg Prod.fst u
  · exact congrArg Prod.fst v
  · exact congrArg Prod.snd u
  · exact congrArg Prod.snd v

theorem array_eq (a b : Motion) :
    array a = array b ↔ a.u = b.u ∧ a.v = b.v := by
  constructor
  · intro e
    have g (i j) := congrFun (congrFun e i) j
    exact ⟨Prod.ext (g false false) (g true false),Prod.ext (g false true) (g true true)⟩
  · rintro ⟨u,v⟩
    unfold array
    rw [u,v]

def value (M : F → Motion) (n : F → F → V2) : Key F → V2
  | .inl i => (M i).shift
  | .inr (.inl (i,false)) => (M i).u
  | .inr (.inl (i,true)) => (M i).v
  | .inr (.inr (i,j)) => n i j

def pack (M : F → Motion) (n : F → F → V2) : Name F → ℝ :=
  fun (k,b) => if b then (value M n k).2 else (value M n k).1

theorem Board.layout.pack_ok (h : D.layout M) (fs : List F) :
    ∃ x, Encodes x M ∧ (D.formula fs).eval x ∧
      ∀ i j, sq2 (extract x (normal i j)) = 1 := by
  have get (i j : F) : ∃ n, sq2 n = 1 ∧
      (i ≠ j → screen n (placed (M i) (D.corners i)) (placed (M j) (D.corners j))) := by
    by_cases e : i = j
    · exact ⟨(1,0),by norm_num [sq2,dot2],fun k => (k e).elim⟩
    obtain ⟨n,a⟩ := (screen_iff _ _).mp (h.2 i j e)
    exact ⟨n,a.1,fun _ => a⟩
  choose n p g using get
  have w : Encodes (pack M n) M := fun _ => ⟨rfl,rfl,rfl⟩
  refine ⟨pack M n,w,?_,p⟩
  simp only [Board.formula,Formula.eval,eval_all,axes_iff]
  refine ⟨fun i _ => (M i).basis,fun k hk => (w.pin k).mpr (h.1 k hk),?_⟩
  intro i _ j _
  split
  · exact rfl
  next ne => exact (w.apart_iff _ _ _ _).mpr (g i j ne)

variable {l : ℕ} [Fintype F]

def Board.reference (D : Board F) (h : D.Small l) (fs : List F) :
    Ten.Reference (Name F) (F × F) where
  relation := D.formula fs
  links := D.welds
  start := fun w => entry w.1
  finish := fun w => entry w.2
  coeff := l
  box := Fintype.card F + l + 2
  weak := (h.ok fs).1
  bits := (h.ok fs).2

theorem Board.exact_iff (h : D.Small l) (fs : List F) (full : ∀ i, i ∈ fs) :
    (D.reference h fs).exact ↔ ∃ M, D.rigid M := by
  constructor
  · rintro ⟨x,w,j⟩
    obtain ⟨M,e,a⟩ := decode (D:=D) full w
    refine ⟨M,a,?_⟩
    intro p hp
    have eq : Ten.read x (entry p.2) = Ten.read x (entry p.1) := j p hp
    rw [e.matrix,e.matrix] at eq
    exact (array_eq _ _).mp eq.symm
  · rintro ⟨M,v,z⟩
    obtain ⟨x,e,w,_⟩ := v.pack_ok fs
    refine ⟨x,w,?_⟩
    intro p hp
    change Ten.read x (entry p.2) = Ten.read x (entry p.1)
    rw [e.matrix,e.matrix]
    exact ((array_eq _ _).mpr (z p hp)).symm

end VertexDecision.Universal

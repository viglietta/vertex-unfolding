import VertexDecision.PatchEval

namespace VertexDecision.Cap.Patch.Select.Header
open GridSweep

variable {V T P I J B : Type} {k r : ℕ} (m : Header V T P) (q : Recipe V T P I k) (n : ℕ)

def triangle (t : Cap.Triangle V T P) : GridSweep.Triangle :=
  let v := m.location q n
  ⟨v (.inr t.a),v (.inr t.b),v t.c⟩

def base (o : I → Bool) (i : I) :=
  let t := m.triangle q n (q.tri i)
  if o i then GridSweep.Triangle.mk t.b t.a t.c else t

variable [DecidableEq I]

def patch (o : I → Bool) (i : I) (t : Fin r) : PatchUnit :=
  ⟨m.base q n o i,q.scripts n o i,m.top + m.r*(t.val+1:ℚ)/(r+1),(q.tri i).c.isLeft,m.r⟩

def table (o : I → Bool) (fixed : J → Cap.Triangle V T P) (N : ℕ) : Data I J N :=
  ⟨m.base q n o,fun i r => (m.patch q n o i r).apex,m.triangle q n ∘ fixed⟩

def upper (o : I → Bool) (depth : ℚ) (t : I → Fin r) : V ⊕ Fin 3 × Disk T P I → Space
  | .inl i => m.location q n (.inl i)
  | .inr (j,d) => match read d with
    | .inl a => m.location q n (.inr (j,a))
    | .inr (l,c) => (m.patch q n o c (t c)).clip depth l j

def core (o : I → Bool) (depth : ℚ) (t : I → Fin r) (pos : B → Space) :=
  Sum.elim (m.upper q n o depth t) pos

end VertexDecision.Cap.Patch.Select.Header

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology

open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

variable {x : A.Tile → V2} {η : ℝ}

variable {n m : ℕ} {τ : A.Lift sel}

variable {s : Seeds} {h' ν' depth' d' r' : ℝ}


open Patch.Select GridSweep
variable {q : RecipeAt A sel} {m0 : HeaderAt A} (k : D.Matches X pos q)
variable (a : D.Configuration X pos δ h ν d r m0) (n : ℕ)
variable (o : Ordinary A.WallIndex sel → Bool) [DecidableEq (Ordinary A.WallIndex sel)]
include k a

local notation "S0" => compile q n o
local notation "P0" => D.platform X pos δ S0 h ν d r

namespace Configuration

theorem base (i : Ordinary A.WallIndex sel) :
    let l := A.plan.arranged A.plates.special sel o i
    let g := m0.base q n o i
    xyz g.a = P0 (.inr l.a) ∧ xyz g.b = P0 (.inr l.b) ∧ xyz g.c = P0 l.c ∧
    (q.tri i).c.isLeft = l.c.isLeft := by
  simp only [Header.base,Header.triangle,arranged,k.tri]
  cases o i <;> simp only [Bool.false_eq_true,↓reduceIte,Cap.Triangle.order,a.location k n o,
    and_true]

theorem patch (i : Ordinary A.WallIndex sel) (t : Fin (A.sizeGrid sel)) :
    (m0.patch q n o i t).plan = D.facePlan X pos δ S0 h ν d r (fun _ => t) i := by
  have g := a.base k n o i
  simp only [Header.patch,PatchUnit.plan,g.1,g.2.1,g.2.2.1,g.2.2.2,Rat.cast_add,
    Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,a.top,a.curve]
  rfl

theorem table {fixed : Join j A.WallIndex → Cap.Triangle (Belt R) A.Tile A.WallIndex}
    (ok : ∀ i, fixed i = A.plan.roof A.plates.special (chosen sel i)) :
    D.TableAt X pos δ S0 h ν d r (m0.table q n o fixed (A.sizeGrid sel)) := by
  refine ⟨fun i => (a.base k n o i).1,fun i => (a.base k n o i).2.1,
    fun i => (a.base k n o i).2.2.1,?_,?_⟩
  · intro i t
    simp only [Header.table,PatchUnit.apex_ok,a.patch k n o]
  intro i
  simp only [Header.table,Function.comp_apply,Header.triangle,GridSweep.Triangle.face,
    a.location k n o,ok]
  rfl

theorem clip (i : Ordinary A.WallIndex sel) (t : A.Lift sel) (dep : ℚ) (m : Row) (j : Fin 3) :
    xyz ((m0.patch q n o i (t i)).clip dep m j) =
      D.realPoint X pos δ S0 h ν dep d r t (.inr (m,i)) j := by
  rw [PatchUnit.clip_ok,a.patch k n o]
  simp only [Header.patch,a.curve]
  rfl

variable [Fintype U] [Fintype K] {C : Cladding A.WallIndex sel}

theorem core (t : A.Lift sel) (dep : ℚ) (b : A.Bottom → Space)
    (e : ∀ v, xyz (b v) = pos d v) (g : D.Deck X pos δ S0 h ν dep d r t C)
    (x) : xyz (m0.core q n o dep t b x) = assign (pos d) P0 C x := by
  rcases x with (i|⟨i,z⟩)|v
  · exact a.location k n o (.inl i)
  · simp only [Header.core,Header.upper,assign,topPos,Sum.elim_inl]
    cases read z with
    | inl u => exact a.location k n o (.inr (i,u))
    | inr y =>
      rcases y with ⟨m,c⟩
      exact (a.clip k n o c t dep m i).trans (g.rim c m i).symm
  exact e v

end Configuration
end VertexDecision.Cap.Pins.Parameters

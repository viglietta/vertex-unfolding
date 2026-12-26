import VertexDecision.SelectCenter

namespace VertexDecision.Cap.Patch.Select
open Flare
variable {V T P I : Type} {k : ℕ}

structure Recipe (V T P I : Type) (k : ℕ) where
  low : V → Point
  rank : T → Fin k
  base : (Fin 3 × T) → V
  shaft : Bool → P → V
  tri : I → Cap.Triangle V T P
  tiles : List T
  corners : List V
  steps : List I

namespace Recipe

variable (q : Recipe V T P I k) (n : ℕ)

def centers (t : T) :=
  chooseCenter n (q.rank t) (q.low (q.base (0,t))) (q.low (q.base (1,t))) (q.low (q.base (2,t)))

def atX : Corner V T P → ℚ
  | .inl v => (q.low v).1
  | .inr (_,.inl (.inl t)) => (q.centers n t).1
  | .inr (_,.inl (.inr p)) => (q.low (q.shaft false p)).1
  | .inr (_,.inr p) => (q.low (q.shaft true p)).1

def extract (o : I → Bool) (i : I) : Input :=
  let t := q.tri i
  let a := q.atX n (.inr t.a)
  let b := q.atX n (.inr t.b)
  ⟨if o i then b else a, if o i then a else b, q.atX n t.c, t.c.isLeft⟩

def reserved :=
  q.tiles.map (fun t => (q.centers n t).1) ++ q.corners.map (fun v => (q.low v).1)

def scripts [DecidableEq I] (o : I → Bool) := batch (q.extract n o) (q.reserved n) q.steps

end Recipe
end VertexDecision.Cap.Patch.Select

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


open Patch.Select

abbrev RecipeAt (A : Pins U K R) {j : A.Tile} (sel : Nonroot j → Fin 3) :=
  Recipe (Belt R) A.Tile A.WallIndex (Ordinary A.WallIndex sel) (Fintype.card A.Tile)

structure Matches (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (q : RecipeAt A sel) : Prop where
  low : ∀ v, cast2 (q.low v) = D.low X pos 0 v
  rank : Function.Injective q.rank
  base : ∀ i, q.base i = A.plan.base i
  shaft : ∀ b p, q.shaft b p = Parameters.shaft A b p
  tri : ∀ i, q.tri i = A.plan.roof A.plates.special i.val
  tiles : ∀ t, t ∈ q.tiles
  corners : ∀ v, v ∈ q.corners
  steps : ∀ i, i ∈ q.steps
  count : q.tiles.length = Fintype.card A.Tile
  size : q.corners.length = Fintype.card (Belt R)
  length : q.steps.length = Fintype.card (Ordinary A.WallIndex sel)

variable {q : RecipeAt A sel} (m0 : D.Matches X pos q)
include m0

theorem Matches.line (n : ℕ) (i) :
    (q.atX n i : ℝ) = (D.collapsed X pos (cast2 ∘ q.centers n) i).1 := by
  rcases i with i|⟨k,(t|p)|p⟩
  · exact congrArg Prod.fst (m0.low i)
  · rfl
  · simp only [Recipe.atX,collapsed,oldLoc,← m0.shaft,← m0.low];rfl
  simp only [Recipe.atX,collapsed,oldLoc,← m0.shaft,← m0.low];rfl

theorem Matches.input (n : ℕ) (o : Ordinary A.WallIndex sel → Bool) (i) :
    D.profile X pos (cast2 ∘ q.centers n) i.val (o i) = (q.extract n o i).read := by
  simp only [profile,Recipe.extract,Input.read,m0.tri]
  cases o i <;> simp only [Bool.false_eq_true,↓reduceIte,m0.line n] <;> rfl

theorem Matches.contains (n : ℕ) (z : ℚ) :
    (z:ℝ) ∈ D.coords X pos (cast2 ∘ q.centers n) → z ∈ q.reserved n := by
  rintro (⟨t,e⟩|⟨v,e⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨t,m0.tiles t,Rat.cast_injective e⟩)
  change (D.low X pos 0 v).1 = (z:ℝ) at e
  rw [← m0.low] at e
  exact List.mem_append_right _ (List.mem_map.mpr ⟨v,m0.corners v,Rat.cast_injective e⟩)

theorem Matches.size_reserved (n : ℕ) :
    (q.reserved n).length = Fintype.card A.Tile + Fintype.card (Belt R) := by
  rw [Recipe.reserved,List.length_append,List.length_map,List.length_map,m0.count,m0.size]

end VertexDecision.Cap.Pins.Parameters

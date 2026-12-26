import VertexDecision.RoofBudget
import VertexDecision.TrialBits

namespace VertexDecision.Cap.Patch.GridSweep
open Flare DiskSection.Alg

variable {n : ℕ}

theorem Triangle.sized {t : Triangle} {p : Point}
    (a : SmallRat3 n (xyz t.a)) (b : SmallRat3 n (xyz t.b))
    (c : SmallRat3 n (xyz t.c)) (d : SmallRat3 n (xyz p)) :
    (t.evaluate p).peak ≤ 2^(107*(n+16)) := by
  have ax := Sized.leaf (r:=t.a.1) a.1
  have ay := Sized.leaf (r:=t.a.2.1) a.2.1
  have az := Sized.leaf (r:=t.a.2.2) a.2.2
  have bx := (Sized.leaf (r:=t.b.1) b.1).sub ax
  have by' := (Sized.leaf (r:=t.b.2.1) b.2.1).sub ay
  have bz := (Sized.leaf (r:=t.b.2.2) b.2.2).sub az
  have cx := (Sized.leaf (r:=t.c.1) c.1).sub ax
  have cy := (Sized.leaf (r:=t.c.2.1) c.2.1).sub ay
  have cz := (Sized.leaf (r:=t.c.2.2) c.2.2).sub az
  have x := (by'.mul cz).sub (bz.mul cy)
  have y := (bz.mul cx).sub (bx.mul cz)
  have z := (bx.mul cy).sub (by'.mul cx)
  have h := ((x.mul ax).add (y.mul ay)).add (z.mul az)
  have q := ((x.mul (Sized.leaf (r:=p.1) d.1)).add
    (y.mul (Sized.leaf (r:=p.2.1) d.2.1))).add (z.mul (Sized.leaf (r:=p.2.2) d.2.2))
  have s : Sized n (t.evaluate p) := q.sub h
  rw [← (t.evaluate_ok p).2]
  exact s.peak

end VertexDecision.Cap.Patch.GridSweep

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


open GridSweep Select

variable {T : GridTables A sel}

theorem test_size (h : TableSize T n)
    (a : A.Lift sel) (i : Ordinary A.WallIndex sel) (u : Fin (A.sizeGrid sel))
    (e : Check (Ordinary A.WallIndex sel) (Join j A.WallIndex)) :
    (T.test a i u e).peak ≤ 2^(107*(n+16)) := by
  rcases e with ⟨k,c⟩|p
  · have t := h.2.1 c (a c)
    obtain ⟨x,y,z⟩ := h.1 c
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) k with rfl|rfl|rfl
    · exact Triangle.sized (t:=(T.base c).facet (T.top c (a c)) 0) z t x (h.2.1 i u)
    · exact Triangle.sized (t:=(T.base c).facet (T.top c (a c)) 1) t x y (h.2.1 i u)
    exact Triangle.sized (t:=(T.base c).facet (T.top c (a c)) 2) y z t (h.2.1 i u)
  obtain ⟨x,y,z⟩ := h.2.2 p
  exact Triangle.sized (t:=T.panel p) x y z (h.2.1 i u)

variable {q : RecipeAt A sel} {v : HeaderAt A} [DecidableEq (Ordinary A.WallIndex sel)]

theorem Configuration.sized
    (o : Ordinary A.WallIndex sel → Bool)
    (k : D.Matches X pos q)
    (a : D.Configuration X pos δ h ν d r v)
    (cost : D.RoofCost X pos δ (compile q m o) h ν depth d r n)
    (fixed : Join j A.WallIndex → Cap.Triangle (Belt R) A.Tile A.WallIndex) :
    TableSize (v.table q m o fixed (A.sizeGrid sel)) (8000*(n+1)) := by
  let U := v.table q m o fixed (A.sizeGrid sel)
  have l (i) := (cost.platform i).mono (by omega : 1100*(n+1) ≤ 8000*(n+1))
  refine ⟨?_,?_,?_⟩
  · intro i
    have c := a.base k m o i
    simp only [Header.table,c.1,c.2.1,c.2.2.1]
    exact ⟨l _,l _,l _⟩
  · intro i t
    simp only [Header.table,PatchUnit.apex_ok,a.patch k m o]
    exact cost.top _ _
  intro p
  simp only [Header.table,Function.comp_apply,Header.triangle,a.location k m o]
  exact ⟨l _,l _,l _⟩

end VertexDecision.Cap.Pins.Parameters

import VertexDecision.RoofSet

namespace VertexDecision.Scan
set_option synthInstance.maxSize 16384
open Cap Cap.Pins Cap.Patch Cap.Patch.Select Cap.Outline

variable {V T P B : Type} {j : T} {sel : Nonroot j → Fin 3}

structure Roof (V P B : Type) {j : T} (sel : Nonroot j → Fin 3) where
  order : Ordinary P sel → Bool
  pos : CoreV V P B sel → Space

def paint [DecidableEq (Ordinary P sel)] (n : ℕ) (H W : Header V T P)
    (base : B → Space) (depth : ℚ) (fixed : Join j P → Triangle V T P)
    (rows : List (GridSweep.Check (Ordinary P sel) (Join j P)))
    {m : ℕ} (q : Recipe V T P (Ordinary P sel) m) (size : ℕ) :
    Roof V P B sel :=
  let p := 20*(n+1)
  let o := H.switches q p
  let table := W.table q p o fixed (size+1)
  let τ := GridSweep.sweep table.score rows ⟨0,Nat.succ_pos _⟩ q.steps
  ⟨o,W.core q p o depth τ base⟩

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ)

def roof {i : A.Tile} (side : Nonroot i → Fin 3) : Roof (Plates.Belt R) A.WallIndex A.Bottom side :=
  let N := 1500*(baseBits n b+Fintype.card R+Fintype.card U+1)
  let S := (compile A r k C M F n b).head
  let es := order k
  let names := numbering r
  let l := roofSet A es (order_all k) r
  let a := outline A es (order_all k) r
  let lines := (l.check side).unique
  let m := fixedBits n b
  let h := Sampling.rational (precision m b)
  let g := grid A es M F names
  let f := gridAt A es M F names (h 3)
  let q := a.recipe side (g.low N S.H) (RoofSet.arrange l.tiles) l.tiles.unique
    ((List.finRange _).map g.index.symm) (l.ordinary side).unique
  let first := g.header g N S.H S.ε (h 0) (h 1) 0 0 q.base a.key
  let next := g.header f N S.H S.ε (h 0) (h 1) (Tilt.scale (h 3)) (h 4) q.base a.key
  let bot := fun v : A.Bottom => Tilt.compress (h 3) (projection A es M F (h 3) v.val)
  paint m first next bot (h 2) (a.fixed side) lines q lines.length

end VertexDecision.Scan

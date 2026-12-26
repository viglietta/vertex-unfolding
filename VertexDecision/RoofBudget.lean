import VertexDecision.RoofTrace

namespace VertexDecision.Scan
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 300000
open Cap Cap.Pins Cap.Patch Cap.Patch.Select Cap.Outline

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ)

def roofTimed {i : A.Tile} (side : Nonroot i → Fin 3) : Roof (Plates.Belt R) A.WallIndex A.Bottom side × ℕ :=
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
  charged m first next bot (h 2) (a.fixed side) lines q


private theorem probe_bound (t c s l x : ℕ) (p : t ≤ 4*x) (q : c ≤ 4*x)
    (r : s ≤ 40*x) (v : l + 1 ≤ 128*x) :
    s*(8*(t+c+5*s)^2) + 107*((l+1)*l*s) ≤ 83968000*x^3 := by
  have z : t+c+5*s ≤ 208*x := by omega
  calc
    _ ≤ (40*x)*(8*(208*x)^2) + 107*((128*x)*(128*x)*(40*x)) := by
      gcongr
      omega
    _ = _ := by ring

open scoped Classical
omit [DecidableEq U] [DecidableEq K] in
theorem stages (l : RoofSet A.Tile A.WallIndex)
    {i : A.Tile} (side : Nonroot i → Fin 3) :
    l.tiles.unique.length ≤ 4*Fintype.card R ∧
    (l.ordinary side).unique.length ≤ 40*Fintype.card R ∧
    (l.check side).unique.length + 1 ≤ 128*Fintype.card R := by
  have x : Fintype.card A.WallIndex + 1 = Fintype.card R*4 := by
    rw [← Fintype.card_option]
    simpa only [← Nat.card_eq_fintype_card] using A.plates.wall_count
  have y := A.exposed_count
  have m := reduced_cap side x y
  have e := lines_length (sel := side) l
  simp only [Listing.length,← Nat.card_eq_fintype_card] at m y e ⊢
  omega
theorem stage_work {i : A.Tile} (side : Nonroot i → Fin 3) :
    (roofTimed A r k C M F n b side).1 = roof A r k C M F n b side ∧
    (roofTimed A r k C M F n b side).2 ≤ 83968000*(Fintype.card R)^3 := by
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
  have z := charged_ok m first next bot (h 2) (a.fixed side) lines q
  have p := stages A l side
  exact ⟨z.1,z.2.trans (probe_bound _ _ _ _ _ p.1 (by
      change ((List.finRange _).map g.index.symm).length ≤ _
      simp) p.2.1 p.2.2)⟩

end VertexDecision.Scan

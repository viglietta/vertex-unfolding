import VertexDecision.OrientedMatch
import VertexDecision.OrientedRun

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline Patch DiskSection Branches
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 640000
set_option maxRecDepth 4096

variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
    (A : Pins U K R) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (ord : Ordinary A.WallIndex sel → Bool)
    (v : CoreV (Plates.Belt R) A.WallIndex A.Bottom sel → V3)
    (b : Batch (UnitDisk A.WallIndex sel))

local notation "Use" => A.plan.shellUses A.plates.special sel ord b.sort A.foundation A.tile_count
local notation "Adj" => A.plan.shellEdge A.plates.special sel ord b.sort A.foundation A.tile_count
local notation "Deck" => A.plan.coreFace A.plates.special sel ord A.foundation A.tile_count v
local notation "At" => install sel v b
local notation "Cut" => splitEdge A.plates.special sel
local notation "Up" => A.plates.pointsUp A.plan A.ordered sel ord b.sort A.tile_count
local notation "F" => CoreF U A.WallIndex sel
local notation "World" => PolyhedralSphere (b.faces Deck) At Use Adj

theorem stand_floor (D : Direction Use Adj) (h : Up D none) (x : R) :
    D.Matches At (.inl (.inl (A.owner x)))
      ⟨v (.inr (A.point x)),v (.inr (A.point (A.along x))),v (.inr (A.point (A.along (A.along x))))⟩ := by
  have r := Plates.bottom_direction (A:=A.plates) (L:=A.plan) (agree:=A.ordered) (sel:=sel)
    (ord:=ord) (chart:=b.sort) (count:=A.tile_count) D x
  refine ⟨_,_,.inr (A.point (A.along (A.along x))),r.2,?_,?_,?_,?_,?_,r.1.mp h,rfl,rfl,rfl⟩
  · exact A.plates.seen x
  · exact A.plates.next_use x
  · exact ⟨A.along (A.along x),(A.stays _).trans (A.stays _),rfl⟩
  · exact fun e => A.long x (A.plates.unique _ _ ((A.stays _).trans (A.stays _)) (Sum.inr.inj e))
  · exact fun e => A.plates.side_ne (A.along x) (Sum.inr.inj e)

def wallChoice (i : Bool) : FaceTriple :=
  let w := host A.plates.special i A.plates.special
  ⟨v (.inr (A.foundation.floor w)),v (.inl (corner (A.plan.foot w))),
    v (.inl (corner (A.plan.foot (A.plan.succ w))))⟩

theorem stand_wall (D : Direction Use Adj) (h : Up D none) (i : Bool) :
    D.Matches At (.inl (coreStart Cut (.inr i))) (A.wallChoice sel v i) := by
  let w := host A.plates.special i A.plates.special
  obtain ⟨r,a,l,q,k⟩ := Plates.wall_direction (A:=A.plates) (L:=A.plan) (agree:=A.ordered)
    (sel:=sel) (ord:=ord) (chart:=b.sort) (count:=A.tile_count) D i
  refine ⟨_,_,_,a,l,q,k,by simp,?_,r.mp h,rfl,rfl,rfl⟩
  exact fun e => Walls.no_loop A.foundation w (A.plan.ridge_inj sel (Sum.inl.inj e))

theorem stand_core (world : World) (D : Direction Use Adj) (h : Up D none) :
    ∃ core : F → FaceTriple, A.CoreOrder sel v core ∧
      (∀ f, D.Matches At (.inl f) (core f)) ∧ (∀ f, (core f).nondegenerate (Deck f)) := by
  have own (u : U) : ∃ x, A.owner x = u := by
    obtain ⟨i,q⟩ := world.occupied (.inl (.inl u))
    rcases i with x|y
    · exact False.elim q
    change A.plates.uses u y at q
    obtain ⟨x,m,_⟩ := q
    exact ⟨x,m⟩
  choose x hx using own
  choose other ho using (fun f : F => D.select_triple world (.inl f))
  let core : F → FaceTriple
    | .inl u => ⟨v (.inr (A.point (x u))),v (.inr (A.point (A.along (x u)))),
        v (.inr (A.point (A.along (A.along (x u)))))⟩
    | .inr none => A.wallChoice sel v false
    | .inr (some e) => if e = Cut then A.wallChoice sel v true else other (.inr (some e))
  have ok (f : F) : D.Matches At (.inl f) (core f) := by
    rcases f with u|(_|e)
    · have a := A.stand_floor sel ord v b D h (x u)
      rw [hx] at a
      exact a
    · exact A.stand_wall sel ord v b D h false
    by_cases m : e = Cut
    · subst e
      simpa only [core,ite_true] using
        (show D.Matches At (.inl (.inr (some Cut))) (A.wallChoice sel v true) from
          A.stand_wall sel ord v b D h true)
    simpa only [core,ite_eq_right m] using (ho (.inr (some e))).1
  refine ⟨core,⟨?_,?_⟩,ok,fun f => (ok f).nondegenerate world⟩
  · intro u
    exact ⟨x u,_,hx u,by rw [A.stays,A.stays],A.long _,A.plates.next_ne _,rfl⟩
  · intro i
    cases i <;> simp [core,coreStart,Shell.firstWall,Shell.filler,wallChoice]

end VertexDecision.Cap.Pins

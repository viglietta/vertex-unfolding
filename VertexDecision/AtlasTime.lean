import VertexDecision.AtlasWork

namespace VertexDecision.Trace.Build.Atlas
open Scan

variable {J : Type}

def fetch (out : Output J) [DecidableEq J] (u : ℕ) (x : J) :=
  seek (fun p => decide (p.owner = u ∧ p.name = x)) out.localPos

def atPanel (out : Output J) (u : ℕ) :=
  seek (fun p => decide (p.owner = u)) out.tree

theorem seek_le {X : Type} (f : X → Bool) (l : List X) :
    (seek f l).2 ≤ l.length + 1 := (seek_eq f l).2

theorem row_count {I : Type} (b : Book I J) (a : Input I J)
    (len : ∀ r ∈ a.roster, (b.corners r.2).length ≤ 18) :
    (build b a).1.tree.length = a.roster.length ∧
    (build b a).1.localPos.length ≤ a.roster.length*18 := by
  constructor
  · simp only [build,List.length_map]
  dsimp only [build]
  rw [List.length_flatMap,List.map_map]
  apply sum_bound
  intro r g
  simp only [Function.comp_apply,page,List.length_map]
  exact len r g

end VertexDecision.Trace.Build.Atlas

noncomputable section
namespace VertexDecision.Trace.Build.Atlas
open Flare Cap Tilt Lock VertexDecision.Array Scan
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option Elab.async false

attribute [local instance] Library.lab Library.test Library.rods

variable {m n : ℕ} (Q : Fin m → Equation (Fin n))
local notation "A" => printKit Q
local notation "U" => Skeleton.Panels (boards Q)
local notation "R" => Kit.Flag (printKit Q)

local notation "startPt" => westAnchor Q fixed_tiny
local notation "es" => order (armId Q)

local notation "S" => source Q
local notation "out" => Prod.fst (build atlas S)

theorem roster_length : (S).roster.length = (panelList Q).data.length := List.length_map _

theorem width_ok : ∀ r ∈ (S).roster, (atlas.corners r.2).length ≤ 18 := by
  intro r t
  obtain ⟨u,rfl⟩ := (used Q r).mp t
  exact shelf_length Q u

theorem find_panel (u : U) : (atPanel out (ident Q u)).1 = some (panel Q u) := by
  refine seek_only _ _ _ ((panels Q _).mpr ⟨u,rfl⟩) ?_
  intro q h
  obtain ⟨v,rfl⟩ := (panels Q _).mp h
  rw [decide_eq_true_eq]
  constructor
  · exact fun e => congrArg (panel Q) (ident_inj Q e)
  exact fun e => congrArg Panel.owner e

theorem find_corner (x : R) :
    (fetch out (ident Q x.1) (key Q x)).1 = some (vertex Q x) := by
  refine seek_only _ _ _ ((vertices Q _).mpr ⟨x,rfl⟩) ?_
  intro q h
  obtain ⟨y,rfl⟩ := (vertices Q _).mp h
  rw [decide_eq_true_eq]
  exact ⟨fun e => congrArg (vertex Q) ((address Q y x).mp e),
    fun e => ⟨congrArg Corner.owner e,congrArg Corner.name e⟩⟩


def budget (b : ℕ) := cost (9*b) (2*(10*b)) (10*b+1)

theorem effort {b : ℕ} (v : panelBudget (n+3*m) ≤ b) :
    (build atlas S).2 ≤ budget b ∧
    (∀ u, (atPanel out u).2 ≤ 9*b+1) ∧
    (∀ u x, (fetch out u x).2 ≤ 162*b+1) := by
  have p := (roster_length Q).trans_le ((panels_bound Q).trans (Nat.mul_le_mul_left _ v))
  have d : (es).length ≤ 10*b := by
    rw [order_size,← (armList Q).length]
    exact ((List.dedup_sublist _).length_le).trans
      ((arms_bound Q).trans (Nat.mul_le_mul_left _ v))
  have g : (S).arcs.length ≤ 2*(10*b) := by
    dsimp only [source]
    rw [List.length_map,pins_size]
    exact Nat.mul_le_mul_left _ d
  have f : (S).fuel ≤ 10*b+1 := Nat.succ_le_succ d
  have r := row_count atlas S (width_ok Q)
  have x := r.1.trans_le p
  have y : (out).localPos.length ≤ 162*b :=
    r.2.trans ((Nat.mul_le_mul_right _ p).trans_eq (by ring))
  refine ⟨(timed atlas S (width_ok Q)).trans ?_,fun u =>
    (seek_le _ _).trans (Nat.succ_le_succ x),fun u j =>
    (seek_le _ _).trans (Nat.succ_le_succ y)⟩
  unfold budget cost
  gcongr

theorem effort_growth {b : ℕ} (p : 1 ≤ b) : budget b ≤ budget 1*b^3 := by
  have h := Pins.Growth.linear b
  have k := Pins.Growth.constant b
  have x := (k 10).mul h
  have i := x.add (k 1) p
  have e := (k 2).mul x
  have g := e.mul (((k 2).mul i).mul i)
  exact (g.add e p).add (((k 9).mul h).mul ((i.add (k 7) p).add (k (18*44)) p)) p

end VertexDecision.Trace.Build.Atlas

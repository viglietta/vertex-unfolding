import VertexDecision.UniversalSouthStart

noncomputable section
namespace VertexDecision.Universal.South
open Flare Trace Trace.Build Tilt Branches UniversalWrite
open VertexDecision.Array (Equation)
open Wire (Sheet route)
open VertexDecision.Universal.Lattice (rate)
open Decor (Sound Weld main anchor)
open Printer (PrintOrder)
open Fabric.Wide (part origin base seat)
open Ten.World (Pose)
open scoped Classical
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {sense : Sheet u h Q → Bool} {big : 40000 ≤ L}
    {S : TileTime.Stations L sense} {d : ℕ} {α : ℕ → Turn}
    {D : Design Q (rate u)} {G : Sheet u h Q → V2 → V2}
    {large : 10^9 ≤ u} {δ : ℝ} {M : Sheet u h Q → Motion}

open VertexDecision.Universal.Lattice (Address StationPart Parts LeadsOf endpiece blockAt read)
open TileTime (stations)
open Distance (Routed Bounded)
open Brace (Job)
open Printing (face pinAt Hook row)
open Ten.Opening (Allowed)
variable {a : Address Q} {Z : Lattice.Parts Q → Pose} {j : Job Q}

open Distance (Rail Block)
open Wire (Frame)
open Regular (cell)
variable {v : Distance.Block Q} {p : Pt} {r : Wire.Frame u h Q} {x : V2}

theorem end_on {y : XY} (g : (start h Q,y) ∈ Exclusive.slots (route u h Q).board.pins) :
    ∃ (e : Distance.Rail u h Q), ∃ f, Block.cell (bottom Q) = Regular.socket e f ∧ y = Rail.tip e f := by
  obtain ⟨p,a,t⟩ := Exclusive.slot_iff.mp g
  rcases List.mem_append.mp a with a|a
  · rcases List.mem_append.mp a with a|a
    · obtain ⟨q,j,rfl⟩ := List.mem_map.mp a
      obtain ⟨v,e,b,s,rfl⟩ := Regular.classify j
      refine ⟨e,b,?_⟩
      cases b <;> rcases t with t|t <;>
        simp only [start,cell,Bool.false_eq_true,ite_false,ite_true,Pin.map,Wire.contact,Prod.mk.injEq,
          Sum.inl.injEq] at t
      · exact ⟨(congrArg Block.cell (Regular.unique h t.1)).trans s,t.2⟩
      · exact (Regular.apart _ _ t.1).elim
      · exact (Regular.apart _ _ t.1).elim
      exact ⟨(congrArg Block.cell (Regular.unique h t.1)).trans s,t.2⟩
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp a
    rcases t with t|t <;> cases (Prod.mk.inj t).1
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp a
  rcases t with t|t
  · exact (Regular.apart (bottom Q) (.inr (.inr l) : Distance.Rail u h Q)
      (Sum.inl.inj (Prod.mk.inj t).1)).elim
  cases (Prod.mk.inj t).1

theorem tip (big : 40000 ≤ L) (S : TileTime.Stations L sense) {y : XY}
    (g : (start h Q,y) ∈ Exclusive.slots (route u h Q).board.pins) :
    (origin big S (start h Q) y).2 = 7/4 := by
  obtain ⟨e,b,c,rfl⟩ := end_on g
  have g := back e b c
  rw [origin,(list_ok big S).2,Regular.lines _ _ _ c]
  change (Regular.offset (0,-12802) + read u (Trunk.post u (Block.cell (bottom Q)) (Regular.other e b))).2 = _
  rw [(Trunk.post_ok _ _ _).read_eq h]
  rw [← c,coordinates] at g
  rw [coordinates]
  norm_num [Regular.offset,Regular.pin,Trace.center,realPt,g]

variable {p : PrintOrder (route u h Q).board}
    {z : Sound p.data.D} {t : p.data.D.graph.Tree}
    {c : Exclusive.Clear p.data.D.pins} {f : Weld p.data.D → Bool}
    {mode : ∀ w, Decor.rankedRole p Decor.active (main f w false) = true ∧
      Decor.rankedRole p Decor.active (main f w true) = false}
    {root : Fin p.data.n}

local notation "B" => seat big S p z t c mode
local notation "I" => p.rank (start h Q)


theorem key_height (k : Decor.Port p.data.D) (a : Decor.owner f k = I) :
    ((base big S p z t c mode).port k).2 = 7/4 := by
  rcases k with b|⟨w,j⟩
  · let v := Exclusive.incidence p.data.D.pins b
    change v.1 = I at a
    have g : (p.rank.symm v.1,v.2) ∈ Exclusive.slots (route u h Q).board.pins :=
      Fabric.printed_slot p (Decor.used _ b)
    change ((base big S p z t c mode).old v.1 v.2).2 = _
    rw [Printing.corner,a,p.rank.symm_apply_apply]
    rw [a,p.rank.symm_apply_apply] at g
    exact tip big S g
  have b : Decor.active (p.rank.symm (main f w false)) = true := (mode w).1
  change main f w false = I at a
  erw [a,p.rank.symm_apply_apply] at b
  exact (Bool.false_ne_true ((Regular.passive h (bottom Q)).symm.trans b)).elim

theorem attached (k : Decor.End p.data.D d) (e : (Decor.graph d f).endAt k = .inl I) :
    (Decor.joint L (base big S p z t c mode).port k).2 = 7/4 := by
  rcases Decor.kinds z L f (base big S p z t c mode).port k with ⟨w,rfl⟩|⟨_,_,_,_,_,b,_⟩
  · rw [Decor.ports] at e
    rw [Decor.port_joint]
    exact key_height _ (Sum.inl.inj e)
  cases b.symm.trans e

end VertexDecision.Universal.South

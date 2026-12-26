import VertexDecision.UniversalWideReach

noncomputable section
namespace VertexDecision.Universal.Fabric.Wide
open Flare Trace Build Ten Ten.World Tilt
open VertexDecision.Universal.Lattice (read unit)
open Decor (Weld Rims Sound main anchor)
open VertexDecision.Array (Equation)
open Printer (PrintOrder)
open Wire (Sheet route)
open scoped Classical
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {sense : Sheet u h Q → Bool} (big : 40000 ≤ L)
    (s : TileTime.Stations L sense)

open Travel (Broad Profile)
open Regular (cell)
variable {v : Distance.Block Q}

open Relation Travel
open VertexDecision.Universal.Lattice (Parts LeadsOf Address owner endpiece)
open Wire (Frame)
variable (g : Profiles s)

open VertexDecision.Universal.Lattice (StationPart address blockAt insertAt Member)

def atJob (h : 0 < u) (p : Address Q) (i : StationPart p) : Sheet u h Q := .inr ⟨p,i⟩

def localPins (h : 0 < u) (p : Address Q) := (blockAt u h p).data.pins

structure Works (g : Profiles s) : Prop where
  ports : ∀ l : LeadsOf u h Q, Broad (item big s g (.inr (endpiece l)))
    (origin big s (.inr (endpiece l)) ((route u h Q).site l)) ∧
    (menu big s g).accepts (.inr (endpiece l)) ((route u h Q).site l)
  internal : ∀ p : Address Q, ∀ k ∈ localPins h p,
    charge big s g (k.map (atJob h p)) ∧ (menu big s g).accepts (atJob h p k.dst) k.right

namespace Works
variable {big s g}

theorem step (a : Works big s g) {p : Address Q} {k : Pin (StationPart p)}
    (w : k ∈ localPins h p) :
    Travel.Via (route u h Q).board (menu big s g).accepts
      (atJob h p k.src) (atJob h p k.dst) := by
  have l := ((route u h Q).embed p).link k w
  exact ⟨_,l,.inl ⟨rfl,rfl,(a.internal p k w).2⟩⟩

theorem cross (a : Works big s g) : Forward big s g := by
  intro z f eq
  let p : Address Q := address f eq
  let first : LeadsOf u h Q := ⟨p,.inl ⟨0,by exact Nat.zero_lt_succ _⟩⟩
  let last : LeadsOf u h Q := ⟨p,.inr ⟨0,by exact Nat.zero_lt_succ _⟩⟩
  have start := approach big s g first (a.ports first).2
  have finish := leave big s g last
  let v := Lattice.firstTip u z
  let k : Pin Member := ⟨.top,.first,v,0⟩
  let l : Pin Member := ⟨.first,.last,Member.diag u,0⟩
  let m : Pin Member := ⟨.last,.low,Member.diag u,Lattice.second u v⟩
  have one := a.step (p:=p) (k:=k) (.head _)
  have two := a.step (p:=p) (k:=l) (.tail _ (.head _))
  have three := a.step (p:=p) (k:=m) (.tail _ (.tail _ (.head _)))
  exact (((start.tail one).tail two).tail three).trans finish

theorem budgets (a : Works big s g) : (menu big s g).attached := by
  intro k hk
  rcases List.mem_append.mp hk with hk|hk
  · rcases List.mem_append.mp hk with hk|hk
    · obtain ⟨q,t,rfl⟩ := List.mem_map.mp hk
      exact edge_charge big s g t
    obtain ⟨q,t,rfl⟩ := List.mem_map.mp hk
    obtain ⟨p,_,l⟩ := List.mem_flatMap.mp t
    obtain ⟨z,u',rfl⟩ := List.mem_map.mp l
    exact (a.internal p z u').1
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hk
  have e : Decor.active (.inl (Wire.tail l) : Sheet u h Q) = true := rfl
  have f := occupied big s g e _ (Exclusive.slot_iff.mpr ⟨_,terminal l,.inl rfl⟩)
  exact f.1.join (a.ports l).1

end Works
end VertexDecision.Universal.Fabric.Wide

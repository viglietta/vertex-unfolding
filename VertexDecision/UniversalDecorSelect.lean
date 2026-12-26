import VertexDecision.UniversalDecorReverse

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {m n : ℕ} {u : ℤ} {h : 0 < u}
    {Q : Fin n → Equation (Fin m)} {d : ℕ}

open Wire (Sheet Frame)
open VertexDecision.Universal.Lattice (Pieces)

def connector : Frame u h Q → Bool
  | .inl (.inl _) => false
  | .inl (.inr _) => true
  | .inr (.inl (_,b)) => !b
  | .inr (.inr _) => true

def short : Bar.Node → Bool
  | .inlet => true
  | .arm _ i => decide (i.val % 2 = 0)
  | _ => false

def socketLink : SocketBlock.Piece → Bool
  | .rack _ k => short k
  | _ => false

def part : (t : Device) → Pieces t → Bool
  | .bar _ => socketLink
  | _ => fun _ => false

def active : Sheet u h Q → Bool
  | .inl i => connector i
  | .inr k => part k.1.val.dev k.2

theorem trunk {p : Pin (Frame u h Q)} (e : p ∈ (Wire.frame u h Q).pins) :
    connector p.src ≠ connector p.dst := by
  rcases List.mem_append.mp e with a|b
  · obtain ⟨q,j,rfl⟩ := List.mem_map.mp a
    obtain ⟨⟨_,_|_⟩,_,rfl⟩ := List.mem_map.mp j <;> nofun
  obtain ⟨⟨t,_|_⟩|l,_,rfl⟩ := List.mem_map.mp b
  · change connector (Wire.support u h t) ≠ true
    rw [Wire.support]
    split <;> nofun
  · nofun
  nofun

theorem bar_step (i : Bar.Node) (b : i ≠ .stem) : short (Bar.parent i) ≠ short i := by
  cases i with
  | stem => contradiction
  | arm side j => cases side <;> fin_cases j <;> decide
  | _ => decide

theorem bar {s : ℤ} {k : ℝ} (r : Bar.Mark s k) (v : XY) (i : SocketBlock.Piece × SocketBlock.Piece)
    (e : i ∈ (SocketBlock.board r v).welds) : socketLink i.1 ≠ socketLink i.2 := by
  rcases List.mem_append.mp e with a|a <;>
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp a <;>
    exact bar_step j ((Bar.member _).mp hj)

theorem inside (h : 0 < u) (z : Trace.Slot) (i : Fin 8) (t : Device) (k : Pieces t × Pieces t)
    (e : k ∈ (Lattice.station u h z i t).data.welds) : part t k.1 ≠ part t k.2 := by
  cases t with
  | check => exact (List.not_mem_nil e).elim
  | hinge => exact (List.not_mem_nil e).elim
  | bar l => exact bar (Bar.rhombus (if l then 10000000 else 0) (u^4) (by positivity)) _ k e

theorem off_terminal (h : 0 < u) (z : Trace.Slot) (i : Fin 8) (t : Device) :
    (∀ x ∈ (Lattice.station u h z i t).first, part t x = false) ∧
    (∀ x ∈ (Lattice.station u h z i t).last, part t x = false) := by
  cases t with
  | check | hinge => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | bar l =>
    constructor <;> intro x hx <;> obtain rfl := List.mem_singleton.mp hx <;> rfl

theorem end_off (l : Lattice.LeadsOf u h Q) :
    active (.inr (Lattice.endpiece l) : Sheet u h Q) = false := by
  rcases l with ⟨p,i|j⟩
  · exact (off_terminal h p.val.port.slot p.val.port.num p.val.dev).1 _ (List.get_mem _ i)
  exact (off_terminal h p.val.port.slot p.val.port.num p.val.dev).2 _ (List.get_mem _ j)

theorem opposite (v : Sheet u h Q × Sheet u h Q) (e : v ∈ (Wire.route u h Q).board.welds) :
    active v.1 ≠ active v.2 := by
  rcases List.mem_append.mp e with b|c
  · rcases List.mem_append.mp b with r|s
    · obtain ⟨p,l,rfl⟩ := List.mem_map.mp r
      rcases List.mem_append.mp l with a|a
      · obtain ⟨_,c,rfl⟩ := List.mem_map.mp a
        obtain ⟨⟨_,_|_⟩,_,rfl⟩ := List.mem_map.mp c <;> nofun
      obtain ⟨t,k,rfl⟩ := List.mem_map.mp a
      exact trunk (p:=Wire.tie u h t) (List.mem_append_right _ (List.mem_map_of_mem k))
    obtain ⟨p,l,rfl⟩ := List.mem_map.mp s
    obtain ⟨j,_,a⟩ := List.mem_flatMap.mp l
    obtain ⟨i,g,rfl⟩ := List.mem_map.mp a
    exact inside h j.val.port.slot j.val.port.num j.val.dev i g
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp c
  change true ≠ active (.inr (Lattice.endpiece l) : Sheet u h Q)
  rw [end_off]
  decide

end VertexDecision.Universal.Decor

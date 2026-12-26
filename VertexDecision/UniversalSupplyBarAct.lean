import VertexDecision.UniversalSupplyBarClear
import VertexDecision.UniversalSupplyTurn

noncomputable section
namespace VertexDecision.Universal.Supply.Bank
open Flare Branches Trace.Build
open VertexDecision.Universal.Lattice (unit rate At)
open VertexDecision.Universal.Distance (barMark shiftMotion)

variable {u : ℤ} {h : 0 < u} {x d o l r : V2} {long : Bool} {a : Turn}

def input (u : ℤ) (long : Bool) : V2 := (if long then rate u^4 else 0,100)

def turn (o : V2) (a : Turn) : Motion :=
  ⟨o,(a.c,a.s),(-a.s,a.c),by
    constructor <;> simp only [sq2,dot2] <;> nlinarith [a.unit]⟩

def cap (u : ℤ) (o d : V2) : Motion :=
  ⟨o+unit u • d,(4/5,3/5),(-3/5,4/5),by constructor <;> norm_num [sq2,dot2]⟩

def model (u : ℤ) (o l r d : V2) (a : Turn) : SocketBlock.Piece → Motion
  | .rack b _ => shiftMotion u (if b then r else l)
  | .stick => turn o a
  | .cap => cap u o d

theorem goal (h : 0 < u) (long : Bool) :
    At u (barMark h long).tip (input u long) := by
  have p : 0 < (u:ℝ) := by exact_mod_cast h
  cases long <;> ext <;> simp [realPt,barMark,Bar.rhombus,input,rate,Lattice.unit_eq] <;>
    field_simp <;> ring

theorem one (h : 0 < u) (long : Bool) :
    At u (barMark h long).left (edge (input u long) (1/10^12)) := by
  have p : 0 < (u:ℝ) := by exact_mod_cast h
  cases long <;> ext <;> simp [realPt,barMark,Bar.rhombus,input,rate,edge,Lattice.unit_eq] <;>
    field_simp <;> ring

theorem two (h : 0 < u) (long : Bool) :
    At u (barMark h long).right (edge (input u long) (-1/10^12)) := by
  have p : 0 < (u:ℝ) := by exact_mod_cast h
  cases long <;> ext <;> simp [realPt,barMark,Bar.rhombus,input,rate,edge,Lattice.unit_eq] <;>
    field_simp <;> ring

theorem turn_at {w : XY} (e : At u w x) (o : V2) (a : Turn) :
    (turn o a).go (realPt w) = o + unit u • a.act x := by
  rw [e.real]
  ext <;> simp [turn,Motion.go,Lock.Plate.world,Lock.place,Turn.act] <;> ring

theorem edge_at (a : Turn) (x : V2) (v : ℝ) : a.act (edge x v) = edge (a.act x) v := by
  ext <;> simp [edge,Turn.act] <;> ring

theorem stick_hit (h : 0 < u) (e : a.act (input u long) = d)
    (w : XY) (hw : w ∈ [(barMark h long).origin,(barMark h long).left,(barMark h long).tip,
      (barMark h long).right]) : ∃ x ∈ rod d, (turn o a).go (realPt w) = o + unit u • x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · refine ⟨0,.inl rfl,?_⟩
    simp [turn,Motion.go,Lock.Plate.world,Lock.place,realPt,barMark,Bar.rhombus]
  · exact ⟨_,.inr (.inr (.inl rfl)),by rw [turn_at (one h long),edge_at,e]⟩
  · exact ⟨_,.inr (.inl rfl),by rw [turn_at (goal h long),e]⟩
  exact ⟨_,.inr (.inr (.inr rfl)),by rw [turn_at (two h long),edge_at,e]⟩

theorem cap_hit (u : ℤ) (w : XY)
    (hw : w ∈ [0,Bar.firstLeg (Bar.scale (u^4)),Bar.lastLeg (Bar.scale (u^4))]) :
    ∃ x ∈ hat d, (cap u o d).go (realPt w) = o + unit u • x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨_,.inl rfl,by simp [cap,Motion.go,Lock.Plate.world,Lock.place,realPt]⟩
  · refine ⟨_,.inr (.inl rfl),?_⟩
    ext <;> simp [cap,Motion.go,Lock.Plate.world,Lock.place,realPt,Bar.firstLeg,
      Bar.scale,Lattice.unit_eq] <;> ring
  refine ⟨_,.inr (.inr rfl),?_⟩
  ext <;> simp [cap,Motion.go,Lock.Plate.world,Lock.place,realPt,Bar.lastLeg,
    Bar.scale,Lattice.unit_eq] <;> ring

end VertexDecision.Universal.Supply.Bank

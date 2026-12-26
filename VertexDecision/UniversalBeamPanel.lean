import VertexDecision.UniversalBeamBoard
import VertexDecision.UniversalTileTimeSense

noncomputable section
namespace VertexDecision.Universal.Beam
open Flare Ten.End
open PhysicalHinge (cycle occurs take_map nine ten)
open Lock.Plate (Perimeter)
open Supply.Bank (edge input)
open VertexDecision.Universal.Lattice (At read unit rate)
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option Elab.async false
variable {d δ : ℝ} {u : ℤ} {h : 0 < u}
open Trace Trace.Build
open VertexDecision.Array (Equation)
open Wire (Sheet route)
open Brace (Job Inside)
open SocketBlock (Piece)
open scoped Classical
set_option synthInstance.maxSize 16384
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {L : ℚ}

abbrev Fitted (sense : Sheet u h Q → Bool) (L : ℚ) (i : Sheet u h Q) :=
  {T // Regular.fitsAt sense L i T}

def finalSense : Sheet u h Q → Bool :=
  TileTime.sense (Brace.preset defaultSense)

theorem ready (a : Job Q) : a.Ready (finalSense (h:=h)) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

def socket (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (a : Job Q) (z : Piece) (p : Decor.socketLink z = false) :
    Fitted finalSense L (a.pack h z) := by
  have r := Device.range large big
  have t := tiny large
  cases z with
  | stick => exact ⟨_,fit a _ L r false⟩
  | cap => exact ⟨_,fit a _ L r true⟩
  | rack up i =>
    change Decor.short i = false at p
    by_cases q : i = .arm false 17
    · subst i
      exact ⟨_,a.jaw_fit big r t up false (ready a |>.2 up false)⟩
    by_cases w : i = .arm true 17
    · subst i
      exact ⟨_,a.jaw_fit big r t up true (ready a |>.2 up true)⟩
    by_cases j : i = .fork
    · subst i
      exact ⟨_,a.fork_fit big (ready a).1 up⟩
    have g : Brace.Plain i := (Brace.Job.kind p (by rintro (_|_) <;> assumption)).resolve_right j
    exact ⟨_,a.plain_fit big finalSense up g⟩

def partAt (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (j : Lattice.Parts Q) (p : Decor.active (u:=u) (h:=h) (.inr j) = false) :
    Fitted finalSense L (.inr j : Sheet u h Q) := by
  by_cases t : Device.supported j.1
  · exact ⟨_,Device.mounted large big j t (fun _ => rfl)⟩
  rcases j with ⟨⟨⟨⟨z,i,v⟩,d,f,g⟩,r⟩,w⟩
  change v = true at r
  subst v
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at g
  cases d with
  | hinge => exact (t (.inl rfl)).elim
  | check k => exact (t (.inr ⟨k,rfl⟩)).elim
  | bar long => exact socket (Q:=Q) (h:=h) large big ⟨z,i,long,f,g⟩ w p

def choose (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (i : Sheet u h Q) (p : Decor.active i = false) : Fitted finalSense L i := by
  rcases i with v|j
  · rcases v with (g|e)|⟨s,_|_⟩|l
    · exact ⟨_,TileTime.frame big (TileTime.compatible _) (.inl g)⟩
    · contradiction
    · contradiction
    · exact ⟨_,TileTime.frame big (TileTime.compatible _) (.inr s)⟩
    contradiction
  exact partAt large big j p

def panel (h : 0 < u) (Q : Fin m → Equation (Fin n)) (large : 10^9 ≤ u) (big : 40000 ≤ L) :
    Regular.Panel h Q L where
  sense := finalSense
  rest i p := (choose large big i p).val
  fit i p := (choose large big i p).property

end VertexDecision.Universal.Beam

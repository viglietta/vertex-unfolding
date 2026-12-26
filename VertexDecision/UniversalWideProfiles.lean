import VertexDecision.UniversalWideBase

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

abbrev Profiles (s : TileTime.Stations L sense) :=
  ∀ j : Lattice.Parts Q, ∀ e, Profile (s.rest j e).rim

def block (big : 40000 ≤ L) (v : Distance.Block Q) : Profile (Prong.slimList L sense v) where
  width := 1
  limit := Regular.Space.budget (Regular.mask sense v)
  own := fun z _ => (Prong.flexible big sense v).own z
  choice := ⟨_,(Prong.flexible big sense v).fit 0⟩

def passive (g : Profiles s) (i : Sheet u h Q) (e : Decor.active i = false) :
    Profile (panel big s i e).rim := by
  rcases i with ((z|l)|⟨y,_|_⟩|w)|j
  · exact block (sense:=sense) big (.inl z)
  · contradiction
  · contradiction
  · exact block (sense:=sense) big (.inr y)
  · contradiction
  exact g j e

variable (g : Profiles s)

def adjust {xs ys : List V2} (e : xs = ys) (p : Profile ys) : Profile xs := e.symm ▸ p

theorem adjust_limit {xs ys : List V2} (e : xs = ys) (p : Profile ys) :
    (adjust e p).limit = p.limit := by subst ys; rfl

theorem adjust_width {xs ys : List V2} (e : xs = ys) (p : Profile ys) :
    (adjust e p).width = p.width := by subst ys; rfl

theorem adjust_can {xs ys : List V2} (e : xs = ys) (p : Profile ys) :
    (adjust e p).can = p.can := by subst ys; rfl

def item (g : Profiles s) (i : Sheet u h Q) : Profile (part big s i).rim := by
  by_cases e : Decor.active i = true
  · exact adjust (live (connectors h Q) h big sense (panel big s) i e).1
      (Travel.Rail.profile ((connectors h Q).part i e) (sense i) big)
  have q : Decor.active i = false := Bool.eq_false_iff.mpr e
  have eq : part big s i = panel big s i q := by rw [part,sheet,dite_eq_right e]
  exact adjust (congrArg Wide.Outline.rim eq) (passive big s g i q)

def origin (i : Sheet u h Q) := atCorner (part big s i).origin (unit u)⁻¹

theorem occupied {i : Sheet u h Q} (e : Decor.active i = true) (x : XY)
    (k : (i,x) ∈ Exclusive.slots (route u h Q).board.pins) :
    Broad (item big s g i) (origin big s i x) ∧ (item big s g i).can (origin big s i x) := by
  have t := Travel.Rail.meet ((connectors h Q).part i e) (sense i) big h
    ((connectors h Q).picked i e x k)
  erw [Broad,item,dite_eq_left e,adjust_width,adjust_limit,adjust_can,origin,part,
    (live (connectors h Q) h big sense (panel big s) i e).2]
  exact t

def menu (g : Profiles s) : Travel.Menu (route u h Q).board Decor.active L where
  xs i := (part big s i).rim
  old := origin big s
  side := (connectors h Q).side sense L
  item := item big s g
  slot i e x j := by
    have t := Travel.Rail.side ((connectors h Q).part i e) (sense i) big x j
    erw [item,dite_eq_left e,adjust_limit,adjust_width,Links.side,dite_eq_left e]
    exact t

end VertexDecision.Universal.Fabric.Wide

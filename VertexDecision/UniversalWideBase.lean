import VertexDecision.UniversalWide
import VertexDecision.UniversalProngTile
import VertexDecision.UniversalTileTimeBeam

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

def panel (i : Sheet u h Q) (e : Decor.active i = false) :
    Wide.Outline (route u h Q).board u i where
  rim := (Prong.face big s i e).rim
  origin := (Prong.face big s i e).origin
  rich := (Prong.face big s i e).rich
  zero := (Prong.face big s i e).zero
  bound := (Prong.face big s i e).bound
  core := (Prong.face big s i e).core
  prior := (Prong.face big s i e).prior

def part (i : Sheet u h Q) := sheet (connectors h Q) h big sense (panel big s) i

variable (p : PrintOrder (route u h Q).board)

def entry (i : Fin p.data.n) (e : Decor.rankedRole p Decor.active i = false) :
    Wide.Outline p.data.D u i where
  rim := (panel big s (p.rank.symm i) e).rim
  origin := (panel big s (p.rank.symm i) e).origin
  rich := (panel big s (p.rank.symm i) e).rich
  zero := (panel big s (p.rank.symm i) e).zero
  bound := (panel big s (p.rank.symm i) e).bound
  core := (panel big s (p.rank.symm i) e).core
  prior x hx := (panel big s (p.rank.symm i) e).prior x (printed_slot p hx)

def numbered (i : Fin p.data.n) := sheet ((connectors h Q).index p) h big
  (sense ∘ p.rank.symm) (entry big s p) i

theorem match_part (i : Fin p.data.n) :
    (numbered big s p i).rim = (part big s (p.rank.symm i)).rim ∧
    (numbered big s p i).origin = (part big s (p.rank.symm i)).origin := by
  by_cases e : Decor.active (p.rank.symm i) = true
  · have q := live ((connectors h Q).index p) h big (sense ∘ p.rank.symm) (entry big s p) i e
    have k := live (connectors h Q) h big sense (panel big s) (p.rank.symm i) e
    exact ⟨q.1.trans k.1.symm,q.2.trans k.2.symm⟩
  have g : ¬ Decor.rankedRole p Decor.active i = true := e
  simp only [numbered,part,sheet,dite_eq_right g,dite_eq_right e]
  exact ⟨rfl,rfl⟩

variable (a : Sound p.data.D) (t : p.data.D.graph.Tree) (c : Exclusive.Clear p.data.D.pins)
    {f : Weld p.data.D → Bool}
    (mode : ∀ w, Decor.rankedRole p Decor.active (Decor.main f w false) = true ∧
      Decor.rankedRole p Decor.active (Decor.main f w true) = false)

theorem holds : Holds ((connectors h Q).index p) h big
    (sense ∘ p.rank.symm) (entry big s p) a (flip:=f) (fun w => (mode w).1)
    (Stock.shown L 0 (.inl true)) := by
  intro w
  dsimp only
  have e := Regular.welded a f w
  have k : Regular.paired (p.rank.symm (Decor.main f w true)) (p.rank.symm (Decor.main f w false))
      (anchor a w) := e.imp (Regular.unrank p) (Regular.unrank p)
  have eq : numbered big s p (Decor.main f w true) = entry big s p _ (mode w).2 := by
    simp only [numbered,sheet,dite_eq_right (Bool.eq_false_iff.mp (mode w).2)]
  unfold numbered at eq
  rw [eq]
  exact (Prong.face big s _ (mode w).2).fit _ _ k (mode w).1

def base := rims ((connectors h Q).index p) h big (sense ∘ p.rank.symm)
  (entry big s p) a t c f (fun w => (mode w).1)

def seat : Decor.Seating (base big s p a t c mode) a L :=
  seating ((connectors h Q).index p) h big (sense ∘ p.rank.symm)
    (entry big s p) a t c (flip:=f) (fun w => (mode w).1) (holds big s p a mode)

end VertexDecision.Universal.Fabric.Wide

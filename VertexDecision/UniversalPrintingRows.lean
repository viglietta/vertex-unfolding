import VertexDecision.UniversalPrintingBase

noncomputable section
namespace VertexDecision.Universal.Printing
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
    {p : PrintOrder (route u h Q).board}
    {a : Sound p.data.D} {t : p.data.D.graph.Tree}
    {c : Exclusive.Clear p.data.D.pins} {f : Weld p.data.D → Bool}
    {mode : ∀ w, Decor.rankedRole p Decor.active (main f w false) = true ∧
      Decor.rankedRole p Decor.active (main f w true) = false}

structure Hook (i : Sheet u h Q) (x : XY) : Prop where
  live : Decor.active i = true
  pair : ∃ k, Decor.active k = false ∧ Regular.paired k i x

theorem hook (a : Sound p.data.D)
    (mode : ∀ w, Decor.rankedRole p Decor.active (main f w false) = true ∧
      Decor.rankedRole p Decor.active (main f w true) = false)
    (w : Weld p.data.D) : Hook (p.rank.symm (main f w false)) (anchor a w) :=
  ⟨(mode w).1,p.rank.symm (main f w true),(mode w).2,
   (Regular.welded a f w).imp (Regular.unrank p) (Regular.unrank p)⟩

structure Outliers (big : 40000 ≤ L) (S : TileTime.Stations L sense) (G : Sheet u h Q → V2 → V2)
    (d : ℕ) (α : ℕ → Turn) : Prop where
  spine : ∀ i x (a : Hook i x) j, row big S G d α i a.live x j (d+3) = face big S G i
  far : ∀ i x (a : Hook i x) j k, k ≤ d+2 → ∀ v, i ≠ v →
    Disjoint (convexHull ℝ (row big S G d α i a.live x j k)) (convexHull ℝ (face big S G v))
  pair : ∀ i x (a : Hook i x) v y (b : Hook v y), (i,x) ≠ (v,y) → ∀ j l k z,
    k ≤ d+2 → z ≤ d+2 →
    Disjoint (convexHull ℝ (row big S G d α i a.live x j k))
      (convexHull ℝ (row big S G d α v b.live y l z))

theorem Outliers.numbered (e : Outliers big S G d α)
    (mode : ∀ w, Decor.rankedRole p Decor.active (main f w false) = true ∧
      Decor.rankedRole p Decor.active (main f w true) = false) :
    Imprint.Fringe (seat big S p a t c mode) d α (G ∘ p.rank.symm) := by
  constructor
  · intro w j
    rw [extras_eq,render]
    exact e.spine _ _ (hook a mode w) j
  · intro w j i r k z
    rw [extras_eq,render]
    exact e.far _ _ (hook a mode w) j i r _ (p.rank.symm.injective.ne z)
  intro w v ne j b i k r q
  rw [extras_eq,extras_eq]
  apply e.pair _ _ (hook a mode w) _ _ (hook a mode v) _ j b i k r q
  intro eq
  obtain ⟨l,g⟩ := Prod.mk.inj eq
  have z := Decor.anchors a t c f (a₁:=(w,false)) (a₂:=(v,false))
    (Prod.ext (p.rank.symm.injective l) g)
  exact ne (congrArg Prod.fst z)

end VertexDecision.Universal.Printing

import VertexDecision.UniversalTileTimePreset

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open Printer
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {h : ∀ i, 0 < u i} {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
  {z : ∀ i, Distance.Block (Q i)} {e : ∀ i, Rail (u i) (h i) (Q i)}

variable {a : ∀ x, Sheet (u x) (h x) (Q x) → Bool}

def Senses (w : A → Word) {n m : A → ℕ} {u : A → ℤ} {h : ∀ i, 0 < u i}
    {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
    (a : ∀ x, Sheet (u x) (h x) (Q x) → Bool) : Prop :=
  ∀ {B : Type} {v : B → Word} (j : B → A) (r : ∀ i, Sheet (u (j i)) (h (j i)) (Q (j i))),
    Fast v (fun i => w (j i)) → Fast v (fun i => Printer.name (r i)) →
      Bit v (fun i => a (j i) (r i))

theorem carried (d : Ready w h Q) (s : Senses w a) : Senses w fun x => sense (a x) := by
  intro B v j r t k
  exact senseT (via d j t) (i:=r) (a:=fun x => a (j x)) k (s j r t k)

theorem carriedVia (s : Senses w a) (j : B → A) (k : Fast v fun i => w (j i)) :
    Senses v fun i => a (j i) := by
  intro C c l y t q
  exact s (fun i => j (l i)) y (k.via l t) q

section
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}

def positive (a : Sheet u h Q → Bool) (z : Distance.Block Q) (k : Fin 4) :=
  ∃ r : Rail u h Q × Bool, Arrives z k r.1 r.2 ∧ (a (edge r.1) ^^ r.2) = true

theorem mask_eq (a : Sheet u h Q → Bool) (z : Distance.Block Q) (k : Fin 4) :
    (if present h z k then some (decide (positive a z k)) else none) = Regular.mask a z k := by
  by_cases w : reaches h z k
  · obtain ⟨⟨e,f⟩,g⟩ := w
    have p : reaches h z k := ⟨(e,f),g⟩
    have b : decide (positive a z k) = (a (edge e) ^^ f) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨⟨x,y⟩,d,t⟩
        obtain ⟨rfl,rfl⟩ := Regular.detect _ _ g d
        exact t
      exact fun l => ⟨(e,f),g,l⟩
    rw [present,decide_eq_true p,ite_eq_left rfl,b,Regular.use_side a g]
  simp [present,w,Regular.mask]

end

theorem maskT (d : Ready w h Q) (s : Senses w a) (p : Fast w fun i => blockName (z i)) :
    Small w fun i => Regular.mask (a i) (z i) := by
  apply Small.over
  intro k
  have c : Bit w fun i => decide (positive (a i) (z i) k) := by
    apply existsT (Given.pair d.rods booleans) (fun i y => Arrives (z i) k y.1 y.2 ∧
      (a i (edge y.1) ^^ y.2) = true)
    intro B v j y t b
    have r : Fast v fun i => railName (y i).1 := left b
    have f : Small v fun i => (y i).2 := Small.bit (f:=fun i => (y i).2) (right b)
    have e := s j (fun i => edge (y i).1) t (edgeT r)
    have x := ((Small.bit e).prod f).post fun q => [q.1 ^^ q.2]
    exact (band (arrivesT (via d j t) (p.via j t) r f (Small.const k)) x).change fun i => by
      dsimp only
      cases a (j i) (edge (y i).1) <;> cases (y i).2 <;> simp
  exact (((presentT d p).prod (Small.bit c)).map fun z =>
    if z.1 k then some z.2 else none).change fun i => mask_eq _ _ _

end VertexDecision.Universal.TileTime

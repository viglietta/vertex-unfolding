import VertexDecision.UniversalDecorTimeMachine

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Decor.Time
open Cap
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word}
  {q : A → Job} {m : A → ℕ}
  {p : ∀ x, Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
  {b : ∀ x, Branch (q x).a.D (q x).d}
  {e : ∀ x, (q x).Strut} {f : ∀ x, (q x).Post}

open Tilt Flare

structure BaseData (q : Job) where
  rim : Fin q.a.n → List P2
  main : Key q.a.D → Bool → P2
  side : Weld q.a.D → Bool → P2

namespace BaseData
variable {q : Job} (s : BaseData q)

def point : Port q.a.D → P2
  | .inl (k,j) => s.main k j
  | .inr (t,j) => s.side t j

def plate (L : ℚ) : q.Post → List P2
  | .inl i => s.rim i
  | .inr (_,v) => boundary L q.d (.inr v)

def pin (L : ℚ) : End q.a.D q.d → P2
  | .inl (.inl k) => s.main k true
  | .inr (.inl k) => s.main k false
  | .inl (.inr (_,v)) => Stock.outgoing L q.d (some v)
  | .inr (.inr (t,v)) => if v.2 = last q.d then s.side t v.1 else (0,0)

def Matches (B : Base q.flip) : Prop :=
  (∀ i, (s.rim i).map real2 = B.rim i) ∧ ∀ i, real2 (s.point i) = B.point i

theorem plate_eq {B : Base q.flip} (fit : s.Matches B) (L : ℚ) (i : q.Post) :
    (s.plate L i).map real2 = outline B L q.d i := by
  rcases i with i|⟨_,i⟩
  · exact fit.1 _
  exact boundary_exact L q.d (.inr i)

theorem pin_eq {B : Base q.flip} (fit : s.Matches B) (L : ℚ) (i : End q.a.D q.d) :
    real2 (s.pin L i) = joint L B.point i := by
  rcases i with (i|⟨_,v⟩)|(i|⟨t,j,k⟩)
  · exact fit.2 (.inl (i,true))
  · rfl
  · exact fit.2 (.inl (i,false))
  simp only [pin,joint]
  split
  · exact fit.2 (.inr (t,j))
  have r : k.val+1 ≠ q.d+3 := by
    intro e
    apply ‹k ≠ last q.d›
    apply Fin.ext
    change k.val = q.d+2
    omega
  rw [Stock.incoming,ite_eq_right r]

def heads {n : ℕ} (p : Fin n → Bool → P2) (i : Fin n) := pairWords (xy (p i true)) (xy (p i false))

def input := pairWords
  (encodeList ((List.finRange q.a.n).map (fun i => UniversalRun.outline (s.rim i))))
  (pairWords (encodeList ((List.finRange q.a.D.pins.length).map (heads s.main)))
    (encodeList ((List.finRange q.a.D.welds.length).map (heads s.side))))

def faceEntry (L : ℚ) (i : q.I) :=
  pairWords (q.faceLine i) (UniversalRun.outline (s.plate L (q.postIndex.symm i)))

def edgeEntry (L : ℚ) (i : q.K) :=
  pairWords (q.edgeLine i) (pairWords (xy (s.pin L (.inl (q.strutIndex.symm i))))
    (xy (s.pin L (.inr (q.strutIndex.symm i)))))

def output (L : ℚ) := pairWords
  (encodeList ((List.finRange (Fintype.card q.Post)).map (s.faceEntry L)))
  (encodeList ((List.finRange (Fintype.card q.Strut)).map (s.edgeEntry L)))

end BaseData

end VertexDecision.Universal.Decor.Time

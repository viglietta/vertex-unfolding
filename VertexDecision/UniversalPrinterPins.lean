import VertexDecision.UniversalPrinterCorners

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board
open VertexDecision.Scan

namespace VertexDecision.Universal.Printer
open VertexDecision.Universal.Lattice Lattice.Time Trace Trace.Build Wire
open VertexDecision.Array (Equation)
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {hu : ∀ x, 0 < u x} {i j n m : A → ℕ} {x y : A → XY}
  {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

def pinWord {I : Type} (c : I → Word) (p : Pin I) :=
  pairWords (pairWords (c p.src) (c p.dst)) (pairWords (pointCode p.left) (pointCode p.right))

theorem contactT {I : A → Type} {a b : ∀ i, I i} {c : ∀ i, I i → Word}
    (s : Fast w fun i => c i (a i)) (t : Fast w fun i => c i (b i)) (p : Point w x) :
    Fast w fun i => pinWord (c i) (Wire.contact (a i) (b i) (x i)) :=
  (s.pair t).pair (p.emit.pair p.emit)

def tieName {L : ℕ} : Trunk.Tie L → Word := prod latticeCode (fun b => [b])

def tieList (L : ℕ) : Listing (Trunk.Tie L) := (rods L).prod Listing.bool

theorem tieInj {L : ℕ} : Function.Injective (@tieName L) := prod_inj lattice_inj bool_inj

theorem tieListT (h : Len w n) :
    Given w (fun i => tieList (n i)) (fun _ => tieName) :=
  Given.pair (latticeList h) booleans

section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

def trunkPin (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) (s : Trunk.Tie (n+3*m)) :
    Pin (Frame u hu Q) := (Trunk.tie u s).map Sum.inl

end

theorem trunkPinT (Q : ∀ x, Fin (m x) → Equation (Fin (n x))) (d : Len w fun i => n i+3*m i)
    (hu : ∀ i, 0 < u i) (h : Zval w u) {t : ∀ i, Trunk.Tie (n i+3*m i)}
    (p : Fast w fun i => tieName (t i)) :
    Fast w fun i => pinWord frameName (trunkPin (u i) (hu i) (Q i) (t i)) := by
  have q : Fast w fun i => latticeCode (t i).1 := left p
  have b : Bit w fun i => (t i).2 := right p
  obtain ⟨f,g,_⟩ := latticeRead d q
  have a := (Fast.const [false,false]).cat f
  have e := (Fast.const [false,false]).cat g
  have r := (Fast.const [false,true]).cat q
  have x := (postT h (gridT f) (gridT g)).emit
  have y := (postT h (gridT g) (gridT f)).emit
  apply (b.branch ((r.pair e).pair (y.pair y)) ((a.pair r).pair (x.pair x))).change
  intro i
  rcases t i with ⟨z,_|_⟩ <;> rfl

theorem pairPinT (hu : ∀ i, 0 < u i) (h : Zval w u) {s : ∀ i, Site (Q i) × Bool}
    (p : Fast w fun i => prod siteCode (fun b => [b]) (s i)) :
    Fast w fun i => pinWord frameName (Wire.tie (u i) (hu i) (.inl (s i))) := by
  have q : Fast w fun i => siteCode (s i).1 := left p
  have b : Bit w fun i => (s i).2 := right p
  have x := (postT h (fromT q) (locT q)).emit
  have y := (postT h (locT q) (fromT q)).emit
  have a := supportT hu q
  have r := linkNameT hu q
  have e := tileNameT hu q
  apply (b.branch ((r.pair e).pair (y.pair y)) ((a.pair r).pair (x.pair x))).change
  intro i
  rcases s i with ⟨z,_|_⟩ <;> rfl

theorem extraPinT (hu : ∀ i, 0 < u i) (h : Zval w u) {g : ∀ i, Extra (u i) (hu i) (Q i)}
    (p : Fast w fun i => extraName (g i)) :
    Fast w fun i => pinWord frameName (Wire.tie (u i) (hu i) (g i)) := by
  apply bySum (i:=g) (c:=fun _ => prod siteCode (fun b => [b])) (d:=fun _ => leadName)
    (f:=fun i x => pinWord frameName (Wire.tie (u i) (hu i) x)) p
  · intro B a j v e q
    exact pairPinT (fun i => hu (j i)) (h.via j e) q
  intro B a j v e q
  have t := mouthT q
  exact contactT (c:=fun _ => frameName) (tileNameT (fun i => hu (j i)) t)
    (tailNameT q) (postT (h.via j e) (locT t) (endT q))

end
end VertexDecision.Universal.Printer

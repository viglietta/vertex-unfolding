import VertexDecision.UniversalPrinterTile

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

theorem spineCornersT (h : EquationTime w Q) {r : B → A} (hw : Fast v fun i => w (r i))
    {g : ∀ i, Backbone (Q (r i))} {z : B → ℤ}
    (k : Zval v z) (p : Fast v fun i => spineName (g i)) :
    Fast v fun i => points ((backbone (z i) (Q (r i))).corners (g i)) := by
  apply bySum (i:=g) (c:=fun _ => gridCode) (d:=fun _ => latticeCode)
    (f:=fun i x => points ((backbone (z i) (Q (r i))).corners x)) p
  · intro C a j b e q
    exact gridCornersT h (r:=fun i => r (j i)) (hw.via j e) (k.via j e) q
  intro C a j b e q
  obtain ⟨f,g,_⟩ := latticeRead (((dim h).via r hw).via j e) q
  exact linkT (k.via j e) (gridT f) (gridT g)

theorem pairCornersT (hu : ∀ i, 0 < u i) (h : Zval w u) {s : ∀ i, Site (Q i) × Bool}
    (p : Fast w fun i => prod siteCode (fun b => [b]) (s i))
    (b : Given w (fun i => sites (Q i)) (fun _ => siteCode))
    (c : Given w (fun i => leadList (u i) (hu i) (Q i)) (fun _ => leadName)) :
    Fast w fun i => points (parts (u i) (hu i) (.inl (s i))) := by
  have q : Fast w fun i => siteCode (s i).1 := left p
  have z : Bit w fun i => (s i).2 := right p
  apply (z.branch (siteTileT hu h q b c) (linkT h (fromT q) (locT q))).change
  intro i
  rcases s i with ⟨x,_|_⟩ <;> rfl

theorem extraCornersT (hu : ∀ i, 0 < u i) (h : Zval w u) {g : ∀ i, Extra (u i) (hu i) (Q i)}
    (p : Fast w fun i => extraName (g i))
    (b : Given w (fun i => sites (Q i)) (fun _ => siteCode))
    (c : Given w (fun i => leadList (u i) (hu i) (Q i)) (fun _ => leadName)) :
    Fast w fun i => points (parts (u i) (hu i) (g i)) := by
  apply bySum (i:=g) (c:=fun _ => prod siteCode (fun b => [b])) (d:=fun _ => leadName)
    (f:=fun i x => points (parts (u i) (hu i) x)) p
  · intro B a j v e q
    exact pairCornersT (fun i => hu (j i)) (h.via j e) q (Rows.via b j e) (Rows.via c j e)
  intro B a j v e q
  exact linkT (h.via j e) (locT (mouthT q)) (endT q)

theorem cornersT (h : EquationTime w Q) (hu : ∀ i, 0 < u i) (k : Zval w u)
    {r : B → A} (hw : Fast v fun i => w (r i))
    {g : ∀ i, Frame (u (r i)) (hu (r i)) (Q (r i))} (p : Fast v fun i => frameName (g i)) :
    Fast v fun i => points ((frame (u (r i)) (hu (r i)) (Q (r i))).corners (g i)) := by
  apply bySum (i:=g) (c:=fun _ => spineName) (d:=fun _ => extraName)
    (f:=fun i x => points ((frame (u (r i)) (hu (r i)) (Q (r i))).corners x)) p
  · intro C a j b e q
    exact spineCornersT h (r:=fun i => r (j i)) (hw.via j e) ((k.via r hw).via j e) q
  intro C a j b e q
  have f := hw.via j e
  exact extraCornersT (fun i => hu (r (j i))) ((k.via r hw).via j e) q
    (Rows.via (sitesT h) (fun i => r (j i)) f)
    (Rows.via (leadsT h hu) (fun i => r (j i)) f)

end
end VertexDecision.Universal.Printer

import VertexDecision.UniversalDecorTimeRequest
import VertexDecision.UniversalDecorTimeSource
import VertexDecision.UniversalStockMachine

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

open Tilt Printer
variable {A B : Type} {w : A → Word} {v : B → Word}
  {q : A → Job} {s : ∀ x, BaseData (q x)}

theorem headsT {m : A → ℕ} {f : ∀ x, Fin (m x) → Bool → P2} (k : Len w m)
    (a : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ x, Fin (m (j x))),
      Fast u (fun x => w (j x)) → Ix u i → ∀ b, ReadPoint u (fun x => f (j x) (i x) b)) :
    Rows w (fun x => List.finRange (m x)) (fun x => BaseData.heads (f x)) :=
  Rows.transform (VertexMachine.enum k)
    (fun j i h t => (a j i h t true).pair (a j i h t false))

theorem baseT (h : Fast w fun x => (q x).input)
    (r : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ x, Fin (q (j x)).a.n),
      Fast u (fun x => w (j x)) → Ix u i →
      Fast u (fun x => UniversalRun.outline ((s (j x)).rim (i x))))
    (a : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ x, Key (q (j x)).a.D),
      Fast u (fun x => w (j x)) → Ix u i → ∀ b, ReadPoint u (fun x => (s (j x)).main (i x) b))
    (b : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ x, Weld (q (j x)).a.D),
      Fast u (fun x => w (j x)) → Ix u i → ∀ b, ReadPoint u (fun x => (s (j x)).side (i x) b)) :
    Fast w fun x => (s x).input := by
  have rims := Rows.transform (VertexMachine.enum (sizeT h))
    (d:=fun x i => UniversalRun.outline ((s x).rim i)) r
  exact rims.pair ((headsT (Rows.size (pinsT h)) (f:=fun x => (s x).main) a).pair
    (headsT (Rows.size (weldsT h)) (f:=fun x => (s x).side) b))

def finished (x : Word) (s : BaseData (source x)) : Request := ⟨source x,s,span x⟩

theorem finishedT {s : ∀ x, BaseData (source x)} (b : Fast id fun x => (s x).input) :
    Fast id fun x => (finished x (s x)).output :=
  decorateT sourceT b spanT

theorem sourcePlates {s : ∀ x, BaseData (source x)} (b : Fast id fun x => (s x).input) :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (finished x (s x)).output ∧ (source x).correct := by
  obtain ⟨M,c,k,r⟩ := singleTape (finishedT b)
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,p,g⟩ := r x
  exact ⟨t,y,v,p,g x rfl,sourceCorrect x⟩

end VertexDecision.Universal.Decor.Time

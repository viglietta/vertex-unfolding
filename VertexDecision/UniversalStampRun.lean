import VertexDecision.UniversalStampKey

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Stamp
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Decor (Weld Sound)
open Decor.Time (Job BaseData Request)
variable {A B : Type} {w : A → Word} {v : B → Word}
    {q : A → Job} {L : A → ℚ} {r : ∀ x, BaseData (q x)}
    {i : ∀ x, Fin (q x).a.n} {p : ∀ x, Decor.Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
    {flag sense : ∀ x, Fin (q x).a.n → Bool}
    {a : ∀ x, Sound (q x).a.D}

theorem plateT (h : Fast w fun x => (q x).input) (a : ∀ x, Sound (q x).a.D)
    (f : Bits w flag) (s : Bits w sense) (l : Qval w L)
    (u : Fast w fun x => (r x).input) (k : Ix w i) :
    Fast w fun x => UniversalRun.outline
      ((paint (q x) (a x) (flag x) (sense x) (L x) (r x)).rim (i x)) := by
  have on := outlineT (readT h k) (bitT s k) l
  have off := Decor.Time.pickT (Decor.Time.rimsT u) k
  refine ((bitT f k).branch on off).change fun x => ?_
  simp only [paint]
  split <;> rfl

theorem mainT (h : Fast w fun x => (q x).input) (a : ∀ x, Sound (q x).a.D)
    (f : Bits w flag) (s : Bits w sense) (l : Qval w L)
    (u : Fast w fun x => (r x).input) (k : Ix w p) (b : Bool) :
    ReadPoint w fun x => (paint (q x) (a x) (flag x) (sense x) (L x) (r x)).main (p x) b := by
  obtain ⟨z,v⟩ := endpointT h k b
  have on := socketT (readT h z) (bitT s z) l v none
  have two := Decor.Time.pickT (Decor.Time.oldEndsT u) k
  have off : ReadPoint w fun x => (r x).main (p x) b := by
    cases b
    · exact right two
    exact left two
  refine ((bitT f z).branch on off).change fun x => ?_
  simp only [paint]
  split <;> rfl

theorem paintT (h : Fast w fun x => (q x).input) (a : ∀ x, Sound (q x).a.D)
    (t : ∀ x, (q x).a.D.graph.Tree) (f : Bits w flag) (s : Bits w sense) (l : Qval w L)
    (u : Fast w fun x => (r x).input) :
    Fast w fun x => (paint (q x) (a x) (flag x) (sense x) (L x) (r x)).input := by
  apply Decor.Time.baseT h
  · intro B b j i e k
    exact plateT (h.via j e) (fun x => a (j x)) (f.via j e) (s.via j e) (l.via j e) (u.via j e) (i:=i) k
  · intro B b j p e k
    exact mainT (h.via j e) (fun x => a (j x)) (f.via j e) (s.via j e) (l.via j e) (u.via j e) (p:=p) k
  intro B b j z e k
  exact portT (h.via j e) (fun x => a (j x)) (fun x => t (j x)) (z:=z) k (s.via j e) (l.via j e)

theorem supplyT (h : Fast w fun x => (q x).input) (a : ∀ x, Sound (q x).a.D)
    (t : ∀ x, (q x).a.D.graph.Tree) (f : Bits w flag) (s : Bits w sense) (l : Qval w L) :
    Fast w fun x => (supply (q x) (a x) (flag x) (sense x) (L x)).input :=
  paintT h a t f s l (blankT h)

end VertexDecision.Universal.Stamp

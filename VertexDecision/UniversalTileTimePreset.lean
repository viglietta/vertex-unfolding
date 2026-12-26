import VertexDecision.UniversalTileTimeRequest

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

variable {i : ∀ x, Sheet (u x) (h x) (Q x)}
  {a : ∀ x, Sheet (u x) (h x) (Q x) → Bool}

theorem settingT (d : Ready w h Q) (g : Fast w fun x => Printer.name (i x)) (b : Bool) :
    Bit w fun x => sense (fun _ => b) (i x) := by
  apply bySum (i:=i) (c:=fun _ => frameName) (d:=fun _ => partName)
    (f:=fun _ r => [sense (fun _ => b) r]) g
  · intro B v j y p q
    apply bySum (i:=y) (c:=fun _ => spineName) (d:=fun _ => extraName)
      (f:=fun x r => [sense (u:=u (j x)) (h:=h (j x)) (Q:=Q (j x)) (fun _ => b) (.inl r)]) q
    · intro C c k z t r
      apply bySum (i:=z) (c:=fun _ => gridCode) (d:=fun _ => latticeCode)
        (f:=fun x a => [sense (u:=u (j (k x))) (h:=h (j (k x))) (Q:=Q (j (k x)))
          (fun _ => b) (.inl (.inl a))]) r
      · exact fun _ _ _ _ => Fast.const [b]
      intro D f l a o s
      exact setT (via (via (via d j p) k t) l o) (e:=fun x => .inl (a x))
        ((Fast.const [false]).cat s) (b:=fun _ => b) (Fast.const [b])
    intro C c k z t r
    apply bySum (i:=z) (c:=fun _ => prod siteCode fun a => [a]) (d:=fun _ => leadName)
      (f:=fun x a => [sense (u:=u (j (k x))) (h:=h (j (k x))) (Q:=Q (j (k x)))
        (fun _ => b) (.inl (.inr a))]) r
    · intro D f l a o s
      have x := setT (via (via (via d j p) k t) l o) (e:=fun x => .inr (.inl (a x).1))
        ((Fast.const [true,false]).cat (left s)) (b:=fun _ => b) (Fast.const [b])
      have u : Bit f fun x => (a x).2 := right s
      exact (u.branch (Fast.const [b]) x).change fun y => by dsimp only; rcases a y with ⟨k,_|_⟩ <;> rfl
    exact fun _ _ _ _ => Fast.const [b]
  exact fun _ _ _ _ => Fast.const [b]

theorem senseT (d : Ready w h Q) (g : Fast w fun x => Printer.name (i x))
    (p : Bit w fun x => a x (i x)) : Bit w fun x => sense (a x) (i x) := by
  refine ((Small.bit p) (fun b x => [sense (fun _ => b) (i x)]) (settingT d g)).change fun x => ?_
  dsimp only
  rcases i x with (z|z)|l
  · cases z <;> rfl
  · rcases z with ⟨t,_|_⟩|k <;> rfl
  rfl

end VertexDecision.Universal.TileTime

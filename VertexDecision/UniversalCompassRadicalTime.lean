import VertexDecision.UniversalCompassIndex
import VertexDecision.UniversalShearCost
import VertexDecision.UniversalTimeDarts

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.Compass
open Cap Cap.Pins Tilt VertexDecision.Dyadic
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}
  {M C : ∀ i, R i → Tilt.P2}


variable {j : A → Fin 3} {p q b c d : A → ℚ} {z : A → Bool}

theorem cutT (a : Qval w p) (h : Qval w q) (s : Qval w b) (t : Qval w c) (g : Qval w d) :
    Eval w fun i => cut (p i) (q i) (b i) (c i) (d i) :=
  ((Eval.atom a).add ((Eval.atom g).mul (Eval.atom s).sqrt)).mul
    ((Eval.atom h).add (Eval.atom t).sqrt).inv

theorem lineT (a : Qval w p) (b : Qval w q) (s : Qval w c) (i : Fin 3) :
    Eval w fun x => line (p x) (q x) (c x) i := by
  by_cases h : i = 0
  · simp only [line,h,ite_true]
    exact cutT a b (constant _) (constant _) (constant _)
  simp only [line,ite_eq_right h]
  exact cutT (negQ b) a (subQ (addQ (mulQ a a) (mulQ b b)) s) s
    (constant (if i = 1 then 1 else -1))

theorem probeT {f : A → Expr} (t : Len w n) (a : Eval w f) (u : Bit w z) :
    Qval w fun i => probe (magnitude (n i)) level (f i) (z i) := by
  have k : Len w fun i => magnitude (n i) := (Len.const 50).mul (t.add (Len.const 1))
  have r : Len w fun i => digits (magnitude (n i)) level :=
    (len_budget k _).add (Len.const 2)
  obtain ⟨_,_,run⟩ := a
  have d := mulQ (constant 2) (inverseQ (twoQ r))
  have y := VertexMachine.Board.Small.bit u
  exact addQ (run k r) (y (fun b i => ratWord
    (if b then 2*((2:ℚ)^digits (magnitude (n i)) level)⁻¹
    else -(2*((2:ℚ)^digits (magnitude (n i)) level)⁻¹))) (fun b => by
      cases b; exact negQ d; exact d))

theorem parameterT (t : Len w n) (a : Qval w p) (b : Qval w q) (s : Qval w c)
    (i : Fast w fun x => VertexMachine.key (j x)) (u : Bit w z) :
    Qval w fun x => probe (magnitude (n x)) level (line (p x) (q x) (c x) (j x)) (z x) :=
  VertexMachine.Board.byPairs i (fun m x => ratWord
    (probe (magnitude (n x)) level (line (p x) (q x) (c x) m) (z x)))
      (fun m => probeT t (lineT a b s m) u)

end VertexDecision.Universal.Compass

import VertexMachine.PrintListings
import VertexMachine.Shift
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Param
variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ} {p q : A → ℚ}
open Dyadic

set_option linter.unusedSectionVars false
open Scan Cap
variable {T : A → Type} [∀ i, DecidableEq (T i)] {d : ∀ i, T i → Word}
  {f : ∀ i, Side (T i) → Side (T i)}

theorem dualTime {l : ∀ i, List (T i)} (z : Rows w l d) (inj : ∀ x, Function.Injective (d x))
    (h : Maps w (fun i => Board.prod key (d i)) (fun i => Board.prod key (d i)) f) :
    Rows w (fun i => dualTable (f i) (l i)) (fun i => edge (d i) key) := by
  unfold dualTable
  apply Source.bind z
  intro B u j i g t
  unfold rim
  generalize List.finRange 3 = ys
  induction ys with
  | nil => exact Fast.const []
  | cons a ys ih =>
    let v x := (a,i x)
    have p : Fast u fun x => Board.prod key (d (j x)) (v x) := (Fast.const (key a)).pair t
    have q := h.call j v g p
    have b := sameT (fun x => Source.prod_inj Source.key_inj (inj (j x))) q p
    have y := (right q).pair (t.pair (Fast.const (key a)))
    refine (b.branch ih (y.pair ih)).change fun x => ?_
    simp only [v,List.filterMap_cons,decide_eq_true_eq]
    split <;> rfl

open Scan Cap
set_option synthInstance.maxSize 16384
variable {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
    {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
    {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
    {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


namespace PinsTime
variable (s : PinsTime w pU pK e a r k)
include s


theorem lead : Fast w fun i => Print.tile (a i) (e i) (leader (a i) (r i) (k i)) :=
  right (s.wallT.get (x:=fun _ => none) (Fast.const [false]))

theorem arcs : Rows w (fun i => seams (a i) (r i) (k i))
    (fun i => edge (Print.tile (a i) (e i)) key) :=
  dualTime s.tileRows (fun i => Print.tileInj _ (s.flags.inj i)) s.mateT

local notation "O" => (fun i => leader (a i) (r i) (k i))
local notation "D" => (fun i => Print.tile (a i) (e i))
local notation "N" => (fun i (y : Nonroot (O i)) => D i y.val)

theorem recTime : Maps w D (fun i => Board.prod (D i) key)
    (fun i y => (record (O i) 0 (seams (a i) (r i) (k i))
      (tiles (a i) (order (k i)) (order_all (k i)) (r i)).length y).2) :=
  ⟨fun j i g t => recordT (fun x => Print.tileInj _ (s.flags.inj (j x)))
    (s.lead.via j g) (z:=fun _ => 0) (Fast.const (key (0:Fin 3)))
    (Rows.via s.arcs j g) ((Rows.size s.tileRows).via j g) t⟩

theorem marksT : Maps w N (fun _ => key) (fun i => marks (a i) (r i) (k i)) :=
  ⟨fun j i g t => right (s.recTime.call j (fun x => (i x).val) g t)⟩

theorem routesT : Maps w N D (fun i => (routes (a i) (r i) (k i)).left) :=
  ⟨fun j i g t => left (s.recTime.call j (fun x => (i x).val) g t)⟩

end PinsTime

end Param
end
end VertexMachine

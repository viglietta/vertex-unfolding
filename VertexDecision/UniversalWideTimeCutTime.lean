import VertexDecision.UniversalWideTimeChoice
import VertexDecision.UniversalWideTimeCarve

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 175000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


open Cap.Outline Cap.Pins
open VertexMachine.Board (sum Small)
open scoped Classical

variable {sel : ∀ x, Nonroot (a x).strip.root → Fin 3}
  (s : PinsTime w pU pK e a r k)
  (root : Fast w fun x => Print.tile (a x) (e x) (a x).strip.root)
  (mark : Maps w (fun x (y : Nonroot (a x).strip.root) => Print.tile (a x) (e x) y.val)
    (fun _ => VertexMachine.key) sel)

  {o : ∀ x, Ordinary (a x).WallIndex (sel x) → Bool}
  (test : Maps w (fun x => Print.ord (a x) (sel x) (e x)) (fun _ => Print.bit) o)
  {d : ∀ x, Slip (a x) (sel x)}
  (row : Print.Data w d (fun x => Print.vertex (a x) (sel x) (e x))
    (fun x => Print.bottom (a x) (e x)) (fun x => Print.unit (a x) (sel x) (e x))
    (fun x => Print.edge (a x) (sel x) (e x)) (fun x => Print.face (a x) (sel x) (e x) (pU x)))

include s root mark test row in
theorem cutT {i : ∀ x, UnitDisk (a x).WallIndex (sel x)}
    (t : Fast w fun x => Print.unit (a x) (sel x) (e x) (i x)) :
    Small w fun x => cuts (a x).strip (a x).sideLabel (sel x) (o x)
      (d x).printer.order (i x) := by
  have g := favoredAtT s root mark t
  have z := (row.chart t).select
  refine ((g.prod z).map fun p =>
    p.1.elim (1:Fin 3) (DiskSection.Alg.perm p.2).symm).change fun x => ?_
  change (favoredAt (a x).strip (sel x) (i x)).elim 1
      ((d x).printer.order (i x)).symm =
    (a x).strip.scheme (sel x) (d x).printer.order (i x)
  rcases i x with (((t|p)|p)|q)|q <;> rfl

omit [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] in
include row in
theorem nativeDocT {i : ∀ x, UnitDisk (a x).WallIndex (sel x)}
    (g : ∀ x, UnitDisk (a x).WallIndex (sel x) → Fin 3)
    (t : Fast w fun x => Print.unit (a x) (sel x) (e x) (i x))
    (choose : Small w fun x => g x (i x)) :
    Fast w fun x => patchCode (bundleDoc (d x) (g x) (i x)) := by
  let z x := (d x).printer.frames (i x)
  let b x := beacons (d x) (i x)
  have h : Qval w b := beaconsT row t
  have f := row.chart t
  exact ((f.seam row.walls).prod choose)
    (fun p x => patchCode (document (z x) p.2 p.1 (b x)))
    (fun p => documentT f p.1 p.2 h)

include s root mark test row in
theorem singleDocT {i : ∀ x, UnitDisk (a x).WallIndex (sel x)}
    (t : Fast w fun x => Print.unit (a x) (sel x) (e x) (i x)) :
    Fast w fun x => patchCode (bundleDoc (d x)
      (cuts (a x).strip (a x).sideLabel (sel x) (o x) (d x).printer.order) (i x)) := by
  exact nativeDocT row _ t (cutT s root mark test row t)

end VertexDecision.Universal.WideTime

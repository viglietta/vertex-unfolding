import VertexDecision.UniversalWideTimeCutTime

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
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

theorem deduplicated {V : Type} (l : List V) {a b : DecidableEq V} :
    @List.dedup V a l = @List.dedup V b l := by rw [Subsingleton.elim a b]

include s root mark test row in
theorem stageT
    {l : ∀ x, List (CoreV (Low (R:=R x)) (a x).WallIndex (a x).Bottom (sel x))}
    (points : Rows w l (fun x => Print.core (a x) (sel x) (e x))) :
    Fast w fun x => packed (stage (d x)
      (cuts (a x).strip (a x).sideLabel (sel x) (o x) (d x).printer.order) (l x)) := by
  let g x := cuts (a x).strip (a x).sideLabel (sel x) (o x) (d x).printer.order
  let z x := stage (d x) (g x) (l x)
  let V x := Print.core (a x) (sel x) (e x)
  let H x := Print.face (a x) (sel x) (e x) (pU x)
  have inj (x) : Function.Injective (V x) := Source.sum_inj (row.cx x) (row.by' x)
  have a : Rows w (fun x => (z x).points) (fun x i => Print.xyz ((d x).pos i)) := by
    have names : Rows w (fun x => (z x).points) V := by
      refine (Rows.dedup points inj).change fun x => ?_
      exact congrArg (fun l => encodeList (l.map (V x))) (deduplicated _)
    refine Rows.transform names ?_
    intro B u j i b t
    exact Print.toCode (row.pos j i b t)
  have b : Rows w (fun x => (z x).faces) (fun x => coreKey (z x)) := by
    have l : Rows w (fun x => (z x).faces) H := by
      refine (Rows.dedup row.faces row.ff).change fun x => ?_
      exact congrArg (fun l => encodeList (l.map (H x))) (deduplicated _)
    refine Rows.transform l ?_
    intro B u j i c t
    apply Rows.transform (d:=fun x q => Print.xyz ((d (j x)).pos q)) (row.row j i c t)
    intro Y v k f e h
    exact Print.toCode (row.pos (fun x => j (k x)) f (c.via k e) h)
  have c : Rows w (fun x => (z x).disks) (fun x => patchCode ∘ (z x).get) := by
    refine Rows.transform row.net.nodes ?_
    intro B u j i c t
    exact singleDocT (s.via j c) (root.via j c) (mark.via j c) (test.via j c)
      (row.via j c) t
  exact a.pair (b.pair c)

end VertexDecision.Universal.WideTime

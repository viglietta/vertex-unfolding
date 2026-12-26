import VertexMachine.BoardRead

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.Trace VertexDecision.Trace.Build VertexDecision.Scan

namespace VertexMachine.Board
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {n m : A → ℕ} {u : B → Word}

section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)}
local notation "U" => Skeleton.Panels (boards Q)
local notation "E" => Skeleton.Arm (boards Q)
local notation "R" => Kit.Flag (printKit Q)
local notation "T" => Tags (Skeleton.kind (boards Q))

def markCode (t : T) : Word := prod mainCode (prod Source.field (fun b => [b])) t.val
def panelCode : U → Word := sum mainCode (markCode (Q:=Q))
def armCode : E → Word := sum edgeCode (markCode (Q:=Q))
def flagCode (x : R) := pairWords (panelCode x.1) (key (Atlas.key Q x))

theorem mark_inj : Function.Injective (markCode (Q:=Q)) :=
  subtype_inj (prod_inj main_inj (prod_inj field_inj bool_inj))

theorem panel_inj : Function.Injective (panelCode (Q:=Q)) := sum_inj main_inj mark_inj

theorem arm_inj : Function.Injective (armCode (Q:=Q)) := sum_inj edge_inj mark_inj

theorem flag_inj : Function.Injective (flagCode (Q:=Q)) := by
  intro x y h
  obtain ⟨a,b⟩ := pair_eq.mp h
  exact (Atlas.address Q x y).mp ⟨congrArg _ (panel_inj a),key_inj b⟩

end

variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}
variable {r : B → A}

theorem markList (h : EquationTime w Q) :
    Given w (fun x => marks (Q x)) (fun _ => markCode) := by
  have p : Given w (fun _ => poles) (fun _ => Source.field) := Fast.const _
  have b : Given w (fun _ => Listing.bool) (fun _ z => [z]) := Fast.const _
  unfold Build.marks labelsAt
  apply givenFilter (Given.pair (pieceList h) (Given.pair p b))
  intro B u j i hw hi
  have a := codedRead h hw (g:=fun x => (i x).1) (left hi)
  have y := fieldSmall (f:=fun x => (i x).2.1) (left (right hi))
  have z := Small.bit (f:=fun x => (i x).2.2) (right (right hi))
  refine ((a.prod (y.prod z)).post (fun t =>
    [Atlas.tokens.needed (some t.1) t.2.1 t.2.2])).change fun x => ?_
  congr 1
  exact Bool.eq_iff_iff.mpr ((Atlas.markTest_iff (Q (j x)) Atlas.tokens (i x)).trans
    (Iff.of_eq decide_eq_true_eq).symm)

theorem panels (h : EquationTime w Q) :
    Given w (fun x => panelList (Q x)) (fun _ => panelCode) :=
  Given.alt (pieceList h) (markList h)

theorem arms (h : EquationTime w Q) :
    Given w (fun x => armList (Q x)) (fun _ => armCode) :=
  Given.alt (edgeList h) (markList h)

theorem panelRead (h : EquationTime w Q) (hw : Fast u (fun x => w (r x)))
    {p : ∀ x, (boards (Q (r x))).Panels} (hp : Fast u (fun x => panelCode (p x))) :
    Small u (fun x => Atlas.label (Q (r x)) (p x)) := by
  apply byPairs
  apply bySum (i:=p) (c:=fun _ => mainCode) (d:=fun _ => markCode)
    (f:=fun x i => key (Atlas.label (Q (r x)) i)) hp
  · intro C y j i hq hi
    exact (codedRead h (r:=fun x => r (j x)) (hw.via j hq) hi).post
      (fun z => key (Atlas.shape (some z)))
  · intro C y j i _ _
    exact Fast.const (key (Atlas.shape none))

theorem flagsList (h : EquationTime w Q) :
    Given w (fun x => flagList (Q x)) (fun _ => flagCode) := by
  let d (x : A) (i : (boards (Q x)).Panels) (j : Lock.Plate.Corner ((printKit (Q x)).list i)) :=
    key (Atlas.key (Q x) ⟨i,j⟩)
  apply Given.sigmaRows (ts:=fun x i => Build.cornersAt ((printKit (Q x)).list i))
    (e:=d) (panels h)
  intro B u r i hw hi
  refine ((panelRead h hw hi).post (fun z => encodeList ((Atlas.atlas.corners z).map key))).change
    fun x => ?_
  have e := congrArg (fun l => l.map (fun p => key p.2)) (Atlas.form_map (Q (r x)) (i x))
  simp only [List.map_map,Function.comp_def] at e
  conv at e => rhs; erw [List.map_map]
  exact congrArg encodeList e

end
end VertexMachine.Board

import VertexDecision.UniversalWideTimeAnchor
import VertexDecision.DiskShortAssign

noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Outline DiskSection
open scoped Classical

def cuts {V T P : Type} (L : Outline V T P) (_special : P)
    (sel : Nonroot L.root → Fin 3) (_order : Ordinary P sel → Bool) (chart : Cap.Outline.Chart P sel) :=
  L.scheme sel chart

theorem seat_table {V T P : Type} [Fintype T] [Fintype P] (L : Outline V T P) (special : P)
    (sel : Nonroot L.root → Fin 3) (order : Ordinary P sel → Bool) (chart : Cap.Outline.Chart P sel)
    (rim : Bool → P → Fin 3) (which : Ordinary P sel → Row → Bool → Bool)
    (count : Fintype.card T + 2 = Fintype.card (Option P))
    {G : Links T (Nonroot L.root)} (hit : L.Hits G sel) (tree : G.Tree) :
    let cut := cuts L special sel order chart
    ∃ f : ∀ d, L.Requests special rim sel order which d → ShortBand.Index,
      ∀ d, Function.Injective (f d) ∧ ∀ e,
        let k := (L.address special sel order chart rim which e.val).1
        chart d (ShortBand.orig (cut d) (f d e)) = k ∧
        chart d (ShortBand.orig (cut d) (ShortBand.next (f d e))) = k := by
  intro cut
  choose f a using fun d => L.assign_short special sel order chart rim which count hit tree d
  exact ⟨f,a⟩

end VertexDecision.Universal.WideTime

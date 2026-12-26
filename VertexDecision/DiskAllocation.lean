import VertexDecision.DiskDemandPlan
import VertexDecision.DiskTrimSeats
import VertexDecision.DiskTrimSection
import VertexDecision.ShortDegreeRoof

noncomputable section
namespace VertexDecision.Cap.Outline
open scoped Classical
set_option maxHeartbeats 400000

variable {V T P : Type} {r : T}
    (L : Outline V T P) (special : P) (rim : Bool → P → Fin 3)
    (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool)
    (which : Ordinary P sel → Row → Bool → Bool)

open DiskSection

abbrev Requests (d : Disk T P (Ordinary P sel)) :=
  {x : TaskOf P sel // (L.visit special rim sel order which x).2 = d}

theorem allocate26 (d : Disk T P (Ordinary P sel)) (sort : Equiv.Perm (Fin 3)) :
    let hubAt := fun x : L.Requests special rim sel order which d =>
      (L.visit special rim sel order which x.val).1
    ∃ (g : Fin 3) (f : L.Requests special rim sel order which d → Trim.Index),
      (L.demand special sel order (sort 1,d) ≤ 7 → g = 1) ∧
      Function.Injective f ∧ ∀ e, sort (Trim.orig g (f e)) = hubAt e ∧
        sort (Trim.orig g (Trim.next (f e))) = hubAt e := by
  intro v
  let num := fun e : L.Requests special rim sel order which d =>
    L.seatNumber special rim sel order (route sel order which e.val)
  apply Trim.assign (fun i => L.demand special sel order (i,d))
    (fun i => L.demand_cap special sel order _) (L.demand_sum special sel order d) sort v num
  · intro e
    have h := L.seat_lt special rim sel order which e.val
    dsimp only [v,num]
    exact h.trans_eq (congrArg (L.demand special sel order) (Prod.ext rfl e.property))
  intro a b eq
  obtain ⟨h,k⟩ := Prod.mk.inj eq
  exact Subtype.ext (L.request_number special rim sel order which
    (Prod.ext (Prod.ext h (a.property.trans b.property.symm)) k))

end VertexDecision.Cap.Outline

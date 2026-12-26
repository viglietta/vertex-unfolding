import VertexDecision.DiskShortPlan

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option Elab.async false

variable {V T P : Type} (L : Outline V T P) (special : P)
    (sel : Nonroot L.root → Fin 3) (order : Ordinary P sel → Bool)
    (chart : Chart P sel)


open Patch

def swapLeft (k : Row) : Row := if k = 0 then 2 else if k = 2 then 0 else k

def swapTask (p : Ordinary P sel → Bool) : TaskOf P sel → TaskOf P sel
  | .inr (.inr ((k,false),i)) =>
    .inr (.inr ((if p i then swapLeft k else k,false),i))
  | x => x

theorem swap_self (p : Ordinary P sel → Bool) : Function.Involutive (L.swapTask sel p) := by
  rintro (j|z|⟨⟨k,_|_⟩,i⟩) <;> try rfl
  have inv : ∀ r, swapLeft (swapLeft r) = r := by decide
  cases e : p i <;> simp [swapTask,e,inv]

variable (rim : Bool → P → Fin 3) (which : Ordinary P sel → Row → Bool → Bool)

def changeRow (i : Ordinary P sel) := xor (order i) (L.earmark sel order chart i)




def address (x : TaskOf P sel) : Address P sel :=
  L.visit special rim sel (L.earmark sel order chart) which (L.swapTask sel (L.changeRow sel order chart) x)

theorem pad (i : Ordinary P sel) (k : Row) (b : Bool) :
    (Sum.inr (L.address special sel order chart rim which (.inr (.inr ((k,b),i)))) :
      Point V T P (Ordinary P sel)) =
      put (L.arranged special sel order i) i
        (choicePort (L.changeRow sel order chart i) k b (which i k b)) := by
  have all := (by decide : ∀ j : Row, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) k
  rcases all with rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    unfold address <;> simp only [swapTask] <;>
    cases ho : order i <;> cases hn : (L.earmark sel order chart) i <;>
    simp [changeRow,ho,hn,swapLeft,visit,route,assign,choicePort,port,index,location,atRim,
      put,orig,arranged,Triangle.order,Patch.corner]

theorem disk_fixed (x : TaskOf P sel) :
    (L.address special sel order chart rim which x).2 =
    (L.visit special rim sel order which x).2 := by
  rcases x with y|z|⟨⟨k,b⟩,i⟩
  · rfl
  · rfl
  have all := (by decide : ∀ j : Row, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) k
  have eq : (L.roof special i.val).a.2 = (L.roof special i.val).b.2 ∨
      (L.earmark sel order chart) i = order i := by
    rcases i with ⟨s|z,m⟩
    · exact .inl rfl
    exact .inr rfl
  rcases eq with eq|eq
  · rcases all with rfl|rfl|rfl|rfl|rfl <;> cases b <;>
      cases ho : order i <;> cases hn : (L.earmark sel order chart) i <;>
      simp [address,swapTask,changeRow,ho,hn,swapLeft,visit,route,assign,location,atRim,eq]
  rcases all with rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    simp [address,swapTask,changeRow,eq,visit,route,assign,location,atRim]

theorem assign_short [Fintype P] [Fintype T]
    (count : Fintype.card T + 2 = Fintype.card (Option P))
    {G : Links T (Nonroot L.root)} (hit : L.Hits G sel) (tree : G.Tree)
    (d : UnitDisk P sel) :
    let ids := L.Requests special rim sel order which d
    let g := L.scheme sel chart d
    ∃ f : ids → ShortBand.Index, Function.Injective f ∧ ∀ e,
      let j := (L.address special sel order chart rim which e.val).1
      chart d (ShortBand.orig g (f e)) = j ∧
      chart d (ShortBand.orig g (ShortBand.next (f e))) = j := by
  intro ids g
  let r := L.address special sel order chart rim which
  let num := fun e : ids => L.seatNumber special rim sel (L.earmark sel order chart) (route sel (L.earmark sel order chart) which (L.swapTask sel (L.changeRow sel order chart) e.val))
  have held (e : ids) : (r e.val).2 = d :=
    (L.disk_fixed special sel order chart rim which e.val).trans e.property
  apply ShortBand.assign g (chart d) (fun e : ids => (r e.val).1) num
  · intro e
    have h := L.seat_lt special rim sel (L.earmark sel order chart) which (L.swapTask sel (L.changeRow sel order chart) e.val)
    exact (h.trans_eq (congrArg (L.demand special sel (L.earmark sel order chart))
      (show r e.val = ((r e.val).1,d) from Prod.ext rfl (held e)))).trans_le
        (L.served special sel order chart hit count tree d _)
  intro a b eq
  obtain ⟨h,k⟩ := Prod.mk.inj eq
  apply Subtype.ext
  apply (L.swap_self sel (L.changeRow sel order chart)).injective
  exact L.request_number special rim sel (L.earmark sel order chart) which
    (Prod.ext (Prod.ext h ((held a).trans (held b).symm)) k)

end VertexDecision.Cap.Outline

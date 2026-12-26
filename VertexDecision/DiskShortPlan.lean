import VertexDecision.DiskAllocation
import VertexDecision.Rotate
import VertexDecision.DiskShortSeats
import VertexDecision.DiskChoiceRow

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


def favored (t : T) : Fin 3 :=
  if e : t = L.root then (L.wall none).1 else sel ⟨t,e⟩

def scheme (d : UnitDisk P sel) : Fin 3 :=
  match d with
  | .inl (.inl (.inl (.inl t))) => (chart d).symm (L.favored sel t)
  | _ => 1

def redirect (g j k : Fin 3) : Bool :=
  decide (g = 1 ∨ ShortBand.capacity g k < ShortBand.capacity g j)

def earmark (i : Ordinary P sel) : Bool :=
  match i.val with
  | .inl s =>
    let d : UnitDisk P sel := along (interior s.2)
    redirect (L.scheme sel chart d) ((chart d).symm s.1) ((chart d).symm (prev s).1)
  | _ => order i

theorem marked (s : Side T) :
    need sel (L.earmark sel order chart) s =
      redirect (L.scheme sel chart (along (interior s.2)))
        ((chart (along (interior s.2))).symm s.1)
        ((chart (along (interior s.2))).symm (prev s).1) := rfl

theorem places : ∀ g j k l : Fin 3, j ≠ k → k ≠ l → l ≠ j →
    5 + (redirect g j k).toNat + (!redirect g l j).toNat +
      (decide (g = j)).toNat ≤ ShortBand.capacity g j := by decide

theorem side_room : ∀ g j : Fin 3, g ≠ j → ShortBand.capacity g j ≤ 6 := by decide
theorem any_room : ∀ g j : Fin 3, ShortBand.capacity g j ≤ 8 := by decide
theorem other_room : ∀ g j : Fin 3, 5 ≤ ShortBand.capacity g j := by decide

variable {G : Links T (Nonroot L.root)} (hit : L.Hits G sel)

theorem favored_nonwall (p : P) (h : L.Hits G sel) :
    L.favored sel (L.wall (some p)).2 ≠ (L.wall (some p)).1 := by
  let s := L.wall (some p)
  intro e
  unfold favored at e
  split at e
  · rename_i a
    have z := L.wall_injective (show L.wall none = s from Prod.ext e a.symm)
    cases z
  · rename_i a
    have f := (h ⟨s.2,a⟩).2.1
    exact f ((L.fixed _).mpr ⟨some p,Prod.ext e.symm rfl⟩)

variable [Fintype T] [Fintype P]
    (count : Fintype.card T + 2 = Fintype.card (Option P)) (tree : G.Tree)

include hit tree count in
theorem extra_only (s : Side T) (h : secondSeat sel (L.extra special s) = true) :
    L.favored sel s.2 = s.1 := by
  obtain ⟨w|e|e,rfl⟩ := L.seats_onto G sel count hit tree s
  · change secondSeat sel (L.extra special (L.wall w)) = true at h
    rw [extra_wall] at h
    cases w with
    | none => exact dite_eq_left rfl
    | some p =>
      have q : start special (some p) ∈ Set.range (chosen sel) := ⟨.inr p,rfl⟩
      rw [secondSeat,ite_eq_left q] at h
      contradiction
  · exact dite_eq_right e.property
  · let z := (sel e,e.val)
    have u : L.mate (L.mate z) ≠ L.mate z := L.mate_free (hit e).2.1
    change secondSeat sel (L.extra special (L.mate z)) = true at h
    rw [extra,dite_eq_right u,L.reverse] at h
    have q : (.inr (.inl z) : Raw T P) ∈ Set.range (chosen sel) := ⟨.inl e,rfl⟩
    rw [secondSeat,ite_eq_left q] at h
    contradiction

include hit tree count in
theorem served (d : UnitDisk P sel) (i : Fin 3) :
    L.demand special sel (L.earmark sel order chart) (i,d) ≤
      ShortBand.capacity (L.scheme sel chart d) ((chart d).symm i) := by
  rcases d with (((t|p)|p)|q)|q
  · let d : UnitDisk P sel := along (interior t)
    let a := (chart d).symm
    let g := L.scheme sel chart d
    let s : Side T := (i,t)
    have eq : g = a (L.favored sel t) := rfl
    have ih : (secondSeat sel (L.extra special s)).toNat ≤ (decide (g = a i)).toNat := by
      cases e : secondSeat sel (L.extra special s) with
      | false => exact Nat.zero_le _
      | true =>
        have u : L.favored sel t = i := L.extra_only special sel hit count tree s e
        rw [eq,u,decide_eq_true rfl]
    have tri : ∀ i : Fin 3, i ≠ i+2 ∧ i+2 ≠ i+1 ∧ i+1 ≠ i := by decide
    have bound := places g (a i) (a (i+2)) (a (i+1))
      (a.injective.ne (tri i).1) (a.injective.ne (tri i).2.1) (a.injective.ne (tri i).2.2)
    change L.capacity special sel (L.earmark sel order chart) s ≤ ShortBand.capacity g (a i)
    rw [capacity,marked,marked,prev_turn]
    exact (Nat.add_le_add_left ih _).trans bound
  all_goals first | exact other_room _ _ | exact le_trans (by decide : 2 ≤ 5) (other_room _ _)

end VertexDecision.Cap.Outline

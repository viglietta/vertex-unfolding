import VertexDecision.CycleOrder
import VertexDecision.RoofShared

noncomputable section
namespace VertexDecision.Cap
open Patch

set_option maxHeartbeats 1200000 in
theorem Patch.rule : ∀ k : Row, ∀ i j : Fin (Patch.cycle k).length,
    Patch.step k ((Patch.cycle k).get i) ((Patch.cycle k).get j) ↔ Circuit.neighbor i j :=
  by decide

namespace Outline
open scoped Classical
variable {V T P : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)

variable (c : Ordinary P sel)
def upperStamp (x : Socket) : UpperV V P sel := .inl (L.stamp special sel order c x)

theorem stamp_upp : Function.Injective (L.upperStamp special sel order c) :=
  fun _ _ e => L.stamp_inj special sel order c (Sum.inl.inj e)

theorem fresh_stamp {a b : Socket} {m : Row} {z : Fin 3}
    (e : a = .inr (m,z))
    (p : L.allEdges special sel order chart
      (L.upperStamp special sel order c a) (L.upperStamp special sel order c b)) :
    ∃ k, Patch.step k a b := by
  subst a
  rcases p with ⟨u,v,t,x,y⟩ | ⟨d,i,j,h,x,y⟩
  · obtain rfl := Sum.inl.inj x
    obtain rfl := Sum.inl.inj y
    rcases t with ⟨a,b,_,x,_⟩|⟨k,f,a,g,s,x,y⟩
    · exact (corner_ne a m c z x).elim
    obtain ⟨_,q,_⟩ := local_counts s
    have t : L.holds special sel order (.inr (k,f)) (.inr (z,Patch.tag m c)) :=
      ⟨a,q.1,x⟩
    have eq : f = c := Subtype.ext (L.only_cell special sel order t)
    subst f
    obtain rfl := L.stamp_inj special sel order c x
    obtain rfl := L.stamp_inj special sel order c y
    exact ⟨k,s⟩
  · cases i with
    | inr _ => cases x
    | inl i =>
      cases j with
      | inr _ => cases y
      | inl j =>
        obtain ⟨u,rfl⟩ : chart d i = z ∧ d = Patch.tag m c :=
          Prod.mk.inj (Sum.inr.inj (Sum.inl.inj x))
        have stamp : L.stamp special sel order c b =
            .inr (chart (Patch.tag m c) j,Patch.tag m c) := (Sum.inl.inj y).symm
        have hb : b = .inr (m,chart (Patch.tag m c) j) := L.stamp_inj special sel order c stamp
        subst b
        exact (mark_edge m _ _ (fun e => DiskMap.irreflexive _ (show
          DiskMap.edge (Sum.inl i) (Sum.inl i) by
            have g := (chart (Patch.tag m c)).injective (u.trans e)
            subst j
            exact h))).2

theorem piece_step (i : Row) {a b : Socket} (ha : a ∈ Patch.cycle i) (hb : b ∈ Patch.cycle i)
    (p : L.allEdges special sel order chart
      (L.upperStamp special sel order c a) (L.upperStamp special sel order c b)) :
    Patch.step i a b := by
  have n : a ≠ b := fun e => L.upper_simple special sel order chart _ (e ▸ p)
  have any : ∃ k, Patch.step k a b := by
    rcases a with a|⟨m,z⟩
    · rcases b with b|⟨m,z⟩
      · obtain ⟨k,s,_⟩ := original_edge a b (fun e => n (congrArg _ e))
        exact ⟨k,s⟩
      · obtain ⟨k,s⟩ := L.fresh_stamp special sel order chart c rfl
          (L.upper_reverse special sel order chart p)
        exact ⟨k,s.symm⟩
    · exact L.fresh_stamp special sel order chart c rfl p
  obtain ⟨k,s⟩ := any
  by_cases e : i = k
  · exact e.symm ▸ s
  obtain ⟨_,t,_⟩ := local_counts s
  exact (pieces_pair i k a b e n ha hb t.1 t.2).1

theorem cell_circuit (k : Row) :
    Circuit (L.allUses special sel order chart (.inl (.inr (k,c))))
      (L.allEdges special sel order chart) := by
  let f := L.upperStamp special sel order c
  let v := Patch.cycle k
  have length : 3 ≤ v.length := Nat.le_trans (by decide : 3 ≤ 6) (cycle_simple k).2.1
  apply Circuit.enumerate length (f ∘ v.get) ((L.stamp_upp special sel order c).comp
    (List.nodup_iff_injective_get.mp (cycle_simple k).1))
  · rintro (x|x)
    · constructor
      · rintro ⟨u,h,rfl⟩
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
        exact ⟨j,rfl⟩
      · rintro ⟨j,e⟩
        exact ⟨v.get j,List.get_mem _ _,Sum.inl.inj e⟩
    · exact ⟨fun e => False.elim e,fun ⟨_,e⟩ => by cases e⟩
  · intro a b
    rw [← Patch.rule]
    exact ⟨L.piece_step special sel order chart c k (List.get_mem _ _) (List.get_mem _ _),
      fun h => .inl ⟨_,_,.inr ⟨k,c,_,_,h,rfl,rfl⟩,rfl,rfl⟩⟩

theorem join_circuit (j : Join r P) :
    Circuit (L.allUses special sel order chart (.inl (.inl j)))
      (L.allEdges special sel order chart) := by
  let i := chosen (P := P) sel j
  let t := L.roof special i
  let f := orig (t.order false)
  have inj := orig_injective ((L.roof_proper special i).order false)
  apply Circuit.enumerate (by decide : 3 ≤ 3) (retain sel ∘ f) ((retain_inj sel).comp inj)
  · rintro (x|x)
    · constructor
      · rintro ⟨u,h,rfl⟩
        obtain ⟨k,rfl⟩ := (orig_iff t false u).mpr h
        exact ⟨k,rfl⟩
      · rintro ⟨k,e⟩
        exact ⟨_,(orig_iff t false _).mp ⟨k,rfl⟩,Sum.inl.inj e⟩
    · exact ⟨fun e => False.elim e,fun ⟨_,e⟩ => by cases e⟩
  · intro a b
    rw [(by decide : ∀ a b : Fin 3, Circuit.neighbor a b ↔ a ≠ b) a b]
    refine ⟨fun e h => L.upper_simple special sel order chart _ (h ▸ e),?_⟩
    intro h
    have live (k) : t.has (f k) := (orig_iff t false _).mp ⟨k,rfl⟩
    exact .inl ⟨_,_,.inl ⟨_,_,⟨i,(L.face_edges special i _ _).mpr
      ⟨inj.ne h,live _,live _⟩⟩,rfl,rfl⟩,rfl,rfl⟩

end Outline
end VertexDecision.Cap

import VertexDecision.FlagCount
import VertexDecision.SurfaceRims

noncomputable section
namespace VertexDecision.Cap.Outline
open scoped Classical
open Patch

set_option synthInstance.maxSize 4096
variable {V T P : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)
variable [Fintype V] [Fintype P] [Fintype T]

theorem piece_count :
    Flags.size (L.holds special sel order) =
      Fintype.card (Join r P) * 3 + Fintype.card (Ordinary P sel) * 36 := by
  rw [Flags.split]
  congr 1
  · rw [Flags.index]
    have three (j : Join r P) : Flags.mass (L.holds special sel order (.inl j)) = 3 := by
      let t := L.roof special (chosen sel j)
      refine Eq.trans ?_ (Fintype.card_fin 3)
      apply Flags.model _ (corner ∘ orig (t.order false))
        (corner_injective.comp (orig_injective ((L.roof_proper special _).order false)))
      intro x
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨k,rfl⟩ := (orig_iff t false a).mpr ha
        exact ⟨k,rfl⟩
      · rintro ⟨k,rfl⟩
        exact ⟨_,(orig_iff t false _).mp ⟨k,rfl⟩,rfl⟩
    simp [three]
  · rw [Flags.transpose]
    apply Flags.product
    intro c
    rw [← Flags.patch]
    exact Flags.map _ _ (fun _ => L.stamp special sel order c)
      (fun _ => L.stamp_inj special sel order c) (fun _ _ => Iff.rfl)

theorem upper_count :
    Flags.size (L.allUses special sel order chart) =
      Fintype.card (Join r P) * 3 + Fintype.card (Ordinary P sel) * 36 +
      Fintype.card (UnitDisk P sel) * 171 := by
  rw [Flags.split]
  congr 1
  · rw [Flags.split_right]
    exact (congrArg₂ Nat.add (L.piece_count special sel order)
      (Flags.none _ (fun _ _ k => k))).trans (Nat.add_zero _)
  · apply Flags.product
    intro d
    rw [← Flags.disk]
    exact Flags.map _ _ (fun _ => Glue.place (mount sel chart) d)
      (fun _ _ _ e => (Glue.disjoint_places _ (mount_disjoint sel chart) e).2)
      (fun _ _ => Iff.rfl)

def bar (w : Option P) (x : UpperV V P sel) :=
  x = L.ridge sel w ∨ x = L.ridge sel (L.succ w)

def prongs (w : Option P) (x : UpperV V P sel) :=
  ∃ b p k, host special b p = w ∧ k ≠ 1 ∧ x = upperSlot sel b p k

theorem prong_count :
    Flags.size (prongs (V := V) special sel) = 4 * Fintype.card P := by
  let j := fun b : Bool => if b then (2:Fin 3) else 0
  let f : Bool × Bool × P → Option P × UpperV V P sel := fun z =>
    (host special z.1 z.2.2,upperSlot sel z.1 z.2.2 (j z.2.1))
  have h : Flags.size (prongs (V := V) special sel) = Fintype.card (Bool × Bool × P) := by
    apply Flags.model _ f
    · rintro ⟨a,b,p⟩ ⟨c,d,q⟩ e
      obtain ⟨rfl,rfl,h⟩ := slot_inj sel (congrArg Prod.snd e)
      have eq : b = d := (by decide : Function.Injective j) h
      rw [eq]
    · rintro ⟨w,x⟩
      constructor
      · rintro ⟨b,p,k,rfl,n,rfl⟩
        rcases (by decide : ∀ i : Fin 3, i ≠ 1 → i = 0 ∨ i = 2) k n with rfl|rfl
        · exact ⟨(b,false,p),rfl⟩
        · exact ⟨(b,true,p),rfl⟩
      · rintro ⟨⟨b,c,p⟩,e⟩
        change (host special b p,upperSlot sel b p (j c)) = (w,x) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨b,p,j c,rfl,(by decide : ∀ t, j t ≠ 1) c,rfl⟩
  rw [h,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  omega

theorem top_count :
    Flags.size (L.top special sel) =
    Fintype.card (Option P) * 2 + 4 * Fintype.card P := by
  have h : L.top special sel = fun w x => L.bar sel w x ∨ prongs special sel w x :=
    funext fun _ => funext fun _ => propext or_assoc.symm
  rw [h,Flags.disjoint,prong_count]
  · congr 1
    rw [Flags.index]
    have b (w : Option P) : Flags.mass (L.bar sel w) = 2 := by
      apply Flags.two
      refine ⟨_,_,(L.ridge_inj sel).ne ?_,fun _ => Iff.rfl⟩
      intro e
      have p := L.follow w
      rw [← e] at p
      exact turn_ne (L.wall w) (Prod.ext (L.corners (L.wall w).2 p) rfl)
    simp [b]
  · rintro w x (rfl|rfl) ⟨b,p,k,_,_,eq⟩ <;> exact L.not_slot sel _ b p k eq

end VertexDecision.Cap.Outline

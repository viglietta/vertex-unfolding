import VertexDecision.SurfaceCycles

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare
open scoped Classical

set_option synthInstance.maxSize 4096

private theorem cover_bound {A B : Type} [Fintype A] [Fintype B]
    (p : A → Prop) (f : B → A) (all : ∀ a, p a → ∃ b, f b = a) :
    Flags.mass p ≤ Fintype.card B := by
  have each (a : {x // p x}) : ∃ b, f b = a.val := all a.val a.property
  choose g eq using each
  exact Fintype.card_le_of_injective g (fun a b e => Subtype.ext
    ((eq a).symm.trans ((congrArg f e).trans (eq b))))

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)
variable [Fintype P] [Fintype T] [Fintype V] [Fintype B]
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))

local notation "live" => Walls.uses (L.deck special sel order chart count C) C

theorem disk_size (d : UnitDisk P sel) (g : DiskMap.Panel) :
    Flags.mass (live (.inl (.inr (d,g)))) ≤ 4 := by
  let v := DiskMap.cycle g
  have h : Flags.mass (live (.inl (.inr (d,g)))) ≤ Fintype.card (Fin v.length) := by
    apply cover_bound _ (fun i => onDisk sel chart d (v.get i))
    intro x h
    obtain ⟨p,z,rfl⟩ := (L.shell_added special sel order chart C count d g x).mp h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((DiskMap.cycle_has _ _).mpr z)
    exact ⟨i,rfl⟩
  rw [Fintype.card_fin] at h
  exact h.trans (DiskMap.simple g).2.2

theorem piece_size (f : Piece P sel) :
    Flags.mass (live (.inl (.inl f))) ≤ 8 := by
  rcases f with j|⟨k,c⟩
  · let t := L.roof special (chosen sel j)
    have h : Flags.mass (live (.inl (.inl (.inl j)))) ≤ Fintype.card (Fin 3) := by
      apply cover_bound _ (fun i => .inl (retain sel (Patch.orig (t.order false) i)))
      rintro ((x|x)|x) p
      · obtain ⟨a,b,rfl⟩ := p
        obtain ⟨i,rfl⟩ := (Patch.orig_iff t false a).mpr b
        exact ⟨i,rfl⟩
      · exact False.elim p
      · exact False.elim p
    exact h.trans (by decide)
  · let v := Patch.cycle k
    have h : Flags.mass (live (.inl (.inl (.inr (k,c))))) ≤ Fintype.card (Fin v.length) := by
      apply cover_bound _ (fun i => .inl (.inl (L.stamp special sel order c (v.get i))))
      rintro ((x|x)|x) p
      · obtain ⟨a,b,rfl⟩ := p
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp b
        exact ⟨i,rfl⟩
      · exact False.elim p
      · exact False.elim p
    rw [Fintype.card_fin] at h
    exact h.trans (Patch.cycle_simple k).2.2

theorem wall_size (w : Option P) : Flags.mass (live (.inr (.inr w))) ≤ 8 := by
  let a := w.getD special
  let v : Bool ⊕ Bool ⊕ Bool × Bool → SurfaceV V P B sel
    | .inl false => .inl (L.ridge sel w)
    | .inl true => .inl (L.ridge sel (L.succ w))
    | .inr (.inl false) => .inr (C.floor w)
    | .inr (.inl true) => .inr (C.floor (L.succ w))
    | .inr (.inr (b,i)) => .inl (upperSlot sel b a (if i then 2 else 0))
  apply le_trans (cover_bound _ v ?_)
  · simp
  rintro (x|x) p
  · rcases p with rfl|rfl|⟨b,k,i,e,ne,rfl⟩
    · exact ⟨.inl false,rfl⟩
    · exact ⟨.inl true,rfl⟩
    have key : k = a := by
      unfold a
      rw [← e]
      unfold host
      split <;> simp_all
    subst k
    rcases (by decide : ∀ j : Fin 3, j ≠ 1 → j = 0 ∨ j = 2) i ne with rfl|rfl
    · exact ⟨.inr (.inr (b,false)),rfl⟩
    · exact ⟨.inr (.inr (b,true)),rfl⟩
  · rcases p with rfl|rfl
    · exact ⟨.inr (.inl false),rfl⟩
    · exact ⟨.inr (.inl true),rfl⟩

theorem side_bound (n : ℕ) (plates : ∀ u, Flags.mass (C.plate u) ≤ n) (f : IndexF U P sel) :
    Flags.mass (L.shellUses special sel order chart C count f) ≤ max n 8 := by
  unfold shellUses
  generalize (shellEquiv special sel).symm f = g
  rcases g with (j|⟨d,p⟩)|u|w
  · exact (L.piece_size special sel order chart C count j).trans (le_max_right _ _)
  · exact (L.disk_size special sel order chart C count d p).trans
      (le_trans (by decide : 4 ≤ 8) (le_max_right _ _))
  · have eq : Flags.mass (live (.inr (.inl u))) = Flags.mass (C.plate u) := by
      apply Flags.image _ _ Sum.inr Sum.inr_injective
      rintro (x|y)
      · exact ⟨fun h => False.elim h,fun ⟨_,_,h⟩ => by contradiction⟩
      · exact ⟨fun a => ⟨y,a,rfl⟩,fun ⟨x,a,h⟩ => (Sum.inr.inj h) ▸ a⟩
    exact eq.le.trans ((plates u).trans (le_max_left _ _))
  · exact (L.wall_size special sel order chart C count w).trans (le_max_right _ _)

end VertexDecision.Cap.Outline

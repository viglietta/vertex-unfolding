import VertexDecision.PinSurface
import VertexDecision.Few

noncomputable section
namespace VertexDecision.Cap
open scoped Classical

namespace Plates
variable {U K R B : Type} (A : Plates U K B R)

theorem visits (b : B) : Few (fun x => A.point x = b) 2 := by
  by_cases e : ∃ x, A.point x = b
  · obtain ⟨x,rfl⟩ := e
    apply Few.two x (A.swap x)
    intro y h
    exact or_iff_not_imp_left.mpr (fun g => (A.flip (Ne.symm g) h.symm).symm)
  · exact (Few.none (fun x h => e ⟨x,h⟩)).weaken (by decide)

theorem plate_visits (b : B) : Few (fun u => A.uses u b) 2 :=
  (A.visits b).map A.owner (fun _ ⟨x,e,h⟩ => ⟨x,h,e⟩)

theorem rear_visits (b : B) : Few (fun x => A.point (A.along x) = b) 2 :=
  (A.visits b).inject A.along (fun _ h => h) (fun _ _ _ _ e => A.along.injective e)

theorem ground_visits (b : B) : Few (fun w => A.ground w = b) 8 := by
  have four : Few (fun _ : Fin 4 => True) 4 := by
    simpa using Few.total (fun _ : Fin 4 => True)
  apply four.fiber (m:=2) Prod.snd (fun _ _ => trivial)
  intro i
  by_cases z : i = 0
  · apply (A.visits b).inject Prod.fst
    · rintro ⟨x,j⟩ ⟨h,rfl⟩
      simp only at z
      simpa [ground,z] using h
    · exact fun _ _ x y e => Prod.ext e (x.2.trans y.2.symm)
  · apply (A.rear_visits b).inject Prod.fst
    · rintro ⟨x,j⟩ ⟨h,rfl⟩
      simp only at z
      simpa [ground,z] using h
    · exact fun _ _ x y e => Prod.ext e (x.2.trans y.2.symm)

theorem band_visits [Fintype R] {V T : Type} (L : Outline V T A.Label)
    (agree : ∀ w, L.succ w = A.walk w) (b : B) :
    Few (fun w => Walls.feet L.perm (A.bands L agree).floor w b) 16 := by
  have k : Few (fun w => (A.bands L agree).floor w = b) 8 :=
    (A.ground_visits b).inject A.mark (fun _ h => h) (fun _ _ _ _ e => A.mark.injective e)
  have j : Few (fun w => (A.bands L agree).floor (L.perm w) = b) 8 :=
    k.inject L.perm (fun _ h => h) (fun _ _ _ _ e => L.perm.injective e)
  exact (k.either j).of_imp (fun _ h => h.imp Eq.symm Eq.symm)

theorem bottom_block (b : B) : Few (fun z => A.loc z = .inr b) 8 := by
  have each (i : Fin 6) : Few (fun z : Token R => A.point (A.along z.1) = b ∧ z.2 = i) 2 :=
    (A.rear_visits b).inject Prod.fst (fun _ h => h.1) (fun _ _ x y e => Prod.ext e (x.2.trans y.2.symm))
  apply (((each 1).either (each 2)).either ((each 3).either (each 5))).of_imp
  rintro ⟨x,i⟩ e
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [loc] at e ⊢ <;> exact e

variable [Fintype B] (h : ∀ u, Flags.mass (A.uses u) ≤ 18)

include h in
theorem plate_block (u : U) : Few (fun z => A.loc z = .inl u) 36 := by
  have k : Few (fun x => A.owner x = u) 18 :=
    (Few.mass.mpr (h u)).inject A.point (fun x e => ⟨x,e,rfl⟩)
      (fun _ _ x y e => A.unique _ _ (x.trans y.symm) e)
  have each (i : Fin 6) : Few (fun z : Token R => A.owner z.1 = u ∧ z.2 = i) 18 :=
    k.inject Prod.fst (fun _ h => h.1) (fun _ _ x y e => Prod.ext e (x.2.trans y.2.symm))
  apply ((each 0).either (each 4)).of_imp
  rintro ⟨x,i⟩ e
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [loc] at e ⊢ <;> exact e

omit [Fintype B] in
theorem at_low (z : Token R) :
    A.loc z = .inl (A.owner (A.low z).1) ∨ A.loc z = .inr (A.ground (A.low z)) := by
  rcases z with ⟨x,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [loc,low,ground]

end Plates

namespace Blocks
variable {Z F V W : Type} (D : Blocks Z F V W)

theorem save_two {m : ℕ} (f : F) (few : Few (fun z => D.block z = f) (m+2)) :
    Few (fun t : D.Chip => D.block t.val = f) m := by
  obtain ⟨s,h,q⟩ := few
  have a := q _ (D.inside f)
  have b := q _ ((D.before (D.seed f)).trans (D.inside f))
  have k : D.next.symm (D.seed f) ≠ D.seed f := by
    intro e
    exact D.no_loop (D.seed f) ((congrArg _ e).symm.trans (D.next.apply_symm_apply _))
  have less : Few (fun z => D.block z = f ∧ D.Live z) m := by
    refine ⟨(s.erase (D.seed f)).erase (D.next.symm (D.seed f)),?_,?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨k,b⟩),Finset.card_erase_of_mem a]
      omega
    · rintro z ⟨e,n,l⟩
      unfold hub at n l
      rw [e] at n l
      exact Finset.mem_erase.mpr ⟨fun x => l ((congrArg D.next x).trans
        (D.next.apply_symm_apply _)),Finset.mem_erase.mpr ⟨n,q _ e⟩⟩
  exact less.inject Subtype.val (fun z e => ⟨e,z.property⟩) (fun _ _ _ _ e => Subtype.ext e)

theorem point_sheet (s : Side D.Chip) :
    ∃ z, D.start z = D.point s ∧ D.block z = D.block s.2.val := by
  rcases s with ⟨i,c⟩
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact ⟨c.val,rfl,rfl⟩
  · exact ⟨D.next c.val,rfl,D.same _⟩
  · exact ⟨D.hub c.val,rfl,D.hub_block _⟩

end Blocks

namespace Plates
variable {U K B R : Type} [Fintype B] [Fintype R] (A : Plates U K B R)

theorem base_visits (surj : Function.Surjective A.point) (h : ∀ u, Flags.mass (A.uses u) ≤ 18)
    (v : Belt R) : Few (fun s => (A.layout surj).base s = v) 40 := by
  let D := A.subdivision surj
  have a := D.save_two (m:=34) (.inl (A.owner v.1)) (A.plate_block h _)
  have b := D.save_two (m:=6) (.inr (A.ground v)) (A.bottom_block _)
  apply (a.either b).inject Prod.snd
  · intro s e
    obtain ⟨z,k,l⟩ := D.point_sheet s
    have g : A.low z = v := k.trans e
    change A.loc z = A.loc s.2.val at l
    have t := A.at_low z
    rw [l,g] at t
    exact t
  · rintro ⟨i,f⟩ ⟨j,g⟩ eq ed e
    change f=g at e
    subst g
    exact Prod.ext ((A.layout surj).corners _ (eq.trans ed.symm)) rfl

end Plates
end VertexDecision.Cap

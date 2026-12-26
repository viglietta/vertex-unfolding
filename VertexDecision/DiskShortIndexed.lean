import VertexDecision.DiskShortCoord

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare
variable (c : Profile) {t : ℝ} {W : V3}

theorem pos_inj (tp : 0 < t) (high : t < c.level.atPt W) : Function.Injective (c.pos t W) := by
  have a (i : Fin 3) : c.anchor i ≠ W := by
    intro e
    have q : c.level.atPt (c.anchor i) = 0 := c.C.level_anchor i
    rw [e] at q
    exact (tp.trans high).ne q.symm
  have b (i : Fin 3) (j : Index) : c.anchor i ≠ c.point t j := by
    intro e
    have q : c.level.atPt (c.anchor i) = 0 := c.C.level_anchor i
    rw [e,c.level_point] at q
    exact tp.ne q.symm
  have d (i : Index) : c.point t i ≠ W := by
    intro e
    exact high.ne ((c.level_point i t).symm.trans (congrArg c.level.atPt e))
  rintro (i|(_|i)) (j|(_|j)) h
  · exact congrArg Sum.inl (c.C.anchor_injective h)
  · exact (a i h).elim
  · exact (b i j h).elim
  · exact (a j h.symm).elim
  · rfl
  · exact (d j h.symm).elim
  · exact (b j i h.symm).elim
  · exact (d i h).elim
  exact congrArg Sum.inr (congrArg some (c.point_injective tp h))

theorem indexed (f : Panel) (x : V3) :
    c.face t W f.1 f.2 x ↔ ∃ i, has c.g f i ∧ c.pos t W i = x := by
  rcases f with ⟨b,i⟩
  cases b
  · change c.lateral t i x ↔ _
    rw [lateral,c.foot_eq,c.foot_eq]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨.inl _,⟨rfl,.inl rfl⟩,rfl⟩
      · exact ⟨.inl _,⟨rfl,.inr rfl⟩,rfl⟩
      · exact ⟨.inr (some _),.inl rfl,rfl⟩
      exact ⟨.inr (some _),.inr rfl,rfl⟩
    rintro ⟨j|(_|j),h,rfl⟩
    · rcases h.2 with rfl|rfl
      · exact .inl rfl
      exact .inr (.inl rfl)
    · cases h
    rcases h with rfl|rfl
    · exact .inr (.inr (.inl rfl))
    exact .inr (.inr (.inr rfl))
  change c.crown t W i x ↔ _
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨.inr (some _),.inl rfl,rfl⟩
    · exact ⟨.inr (some _),.inr rfl,rfl⟩
    exact ⟨.inr none,rfl,rfl⟩
  rintro ⟨j|(_|j),h,rfl⟩
  · cases h.1
  · exact .inr (.inr rfl)
  rcases h with rfl|rfl
  · exact .inl rfl
  exact .inr (.inl rfl)

end VertexDecision.DiskSection.ShortBand.Profile

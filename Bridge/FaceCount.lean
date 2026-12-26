import Bridge.Column

namespace Bridge.Column

open Bridge.Root ConvexUnfolding.SectionI.H1Cert

theorem stacked_count {α : Type} {mem : α → Nat → Prop} {n : Nat} {T : α → Prop}
    (history : Stacked mem n T) :
    ∃ fs : List α, fs.Nodup ∧ (∀ f, f ∈ fs ↔ T f) ∧ fs.length + 5 = 2 * n := by
  classical
  induction history with
  | base f _ one =>
    refine ⟨[f], by simp, ?_, rfl⟩
    intro g
    simp [one g]
  | @add n T T' f a b c i j k before localStep ih =>
    obtain ⟨fs, nd, enumerates, len⟩ := ih
    have change := localStep before.invariant.1
    obtain ⟨ab, bc, ac⟩ := Dual.sg_ne change
    have fresh (g : α) (hg : g ∈ fs.erase f) : g ≠ a ∧ g ≠ b ∧ g ≠ c :=
      Dual.sg_old_ne change g ((enumerates g).mp (nd.mem_erase_iff.mp hg).2)
    have na : a ∉ fs.erase f := fun h => (fresh a h).1 rfl
    have nb : b ∉ fs.erase f := fun h => (fresh b h).2.1 rfl
    have nc : c ∉ fs.erase f := fun h => (fresh c h).2.2 rfl
    refine ⟨a :: b :: c :: fs.erase f, ?_, ?_, ?_⟩
    · simp [ab, bc, ac, na, nb, nc, nd.erase f]
    · intro g
      rw [Dual.sg_T' change, List.mem_cons, List.mem_cons, List.mem_cons,
        nd.mem_erase_iff, enumerates]
      grind
    · have old : f ∈ fs := (enumerates f).mpr (Dual.sg_Tf change)
      simp only [List.length_cons, List.length_erase_of_mem old]
      have pos := List.length_pos_iff_exists_mem.mpr ⟨f, old⟩
      omega

theorem face_count (flags : List Bool) :
    ∃ fs : List Triangle, fs.Nodup ∧ (∀ f, f ∈ fs ↔ (build flags).faces f) ∧
      fs.length = 2 * (1 + flags.length + flags.count true) + 1 := by
  obtain ⟨fs, nd, enumerates, len⟩ := stacked_count (built flags).1
  rw [size] at len
  exact ⟨fs, nd, enumerates, by omega⟩

private theorem numbered_nodup (fs : List Triangle) (num : Triangle → Nat)
    (nd : fs.Nodup) (inj : ∀ f ∈ fs, ∀ g ∈ fs, num f = num g → f = g) :
    (fs.map num).Nodup := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_, ih nd ?_⟩
    · intro h
      obtain ⟨g, hg, eq⟩ := List.mem_map.mp h
      exact fresh ((inj g (by simp [hg]) f (by simp) eq) ▸ hg)
    · exact fun u hu v hv => inj u (by simp [hu]) v (by simp [hv])

theorem numbered_count (flags : List Bool) (vs : List Nat) (num : Triangle → Nat)
    (nd : vs.Nodup)
    (inj : ∀ f g, (build flags).faces f → (build flags).faces g → num f = num g → f = g)
    (cover : ∀ i, i ∈ vs ↔ ∃ f, (build flags).faces f ∧ num f = i) :
    vs.length = 2 * (1 + flags.length + flags.count true) + 1 := by
  obtain ⟨fs, faces, enumerates, len⟩ := face_count flags
  have distinct := numbered_nodup fs num faces (fun f hf g hg =>
    inj f g ((enumerates f).mp hf) ((enumerates g).mp hg))
  have perm : vs.Perm (fs.map num) := by
    apply (List.perm_ext_iff_of_nodup nd distinct).mpr
    intro i
    simp only [cover, List.mem_map, enumerates]
  rw [perm.length_eq, List.length_map, len]

end Bridge.Column

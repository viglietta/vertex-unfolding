import VertexDecision.RankLaw

namespace VertexDecision.DiskSection.Angle

def next (s : Finset ℚ) (x : ℚ) : ℚ :=
  if h : (s.filter fun y => x < y).Nonempty then (s.filter fun y => x < y).min' h else x

def samples (s : Finset ℚ) := s ∪ s.image (fun x => (x+next s x)/2)

theorem sample_card (s : Finset ℚ) : (samples s).card ≤ 2*s.card := by
  rw [two_mul,samples]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

def Keeps (s : Finset ℚ) (a b : ℝ) :=
  ∀ x ∈ s, ((x:ℝ) < a ↔ (x:ℝ) < b) ∧ (a < (x:ℝ) ↔ b < (x:ℝ))

theorem choose {s : Finset ℚ} {a : ℝ} {d : ℚ}
    (l : -d ∈ s) (h : d ∈ s) (k : |a| ≤ (d:ℝ)) :
    ∃ b ∈ samples s, |(b:ℝ)| ≤ d ∧ Keeps s a b := by
  classical
  by_cases e : ∃ x ∈ s, (x:ℝ) = a
  · obtain ⟨x,z,rfl⟩ := e
    exact ⟨x,Finset.mem_union_left _ z,k,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  have bad (x) (p : x ∈ s) : (x:ℝ) ≠ a := fun t => e ⟨x,p,t⟩
  have left : (s.filter fun x : ℚ => (x:ℝ) < a).Nonempty :=
    ⟨-d,Finset.mem_filter.mpr ⟨l,lt_of_le_of_ne (by rw [Rat.cast_neg];exact (abs_le.mp k).1) (bad _ l)⟩⟩
  have right : (s.filter fun x : ℚ => a < (x:ℝ)).Nonempty :=
    ⟨d,Finset.mem_filter.mpr ⟨h,lt_of_le_of_ne (abs_le.mp k).2 (bad _ h).symm⟩⟩
  let u := (s.filter fun x : ℚ => (x:ℝ) < a).max' left
  let v := (s.filter fun x : ℚ => a < (x:ℝ)).min' right
  obtain ⟨pu,tu⟩ := Finset.mem_filter.mp (Finset.max'_mem _ left)
  obtain ⟨pv,tv⟩ := Finset.mem_filter.mp (Finset.min'_mem _ right)
  change (u:ℝ) < a at tu
  change a < (v:ℝ) at tv
  have r (x : ℚ) (p : x ∈ s) : x ≤ u ∨ v ≤ x := by
    rcases lt_or_gt_of_ne (bad x p) with i|i
    · exact .inl (Finset.le_max' _ x (Finset.mem_filter.mpr ⟨p,i⟩))
    exact .inr (Finset.min'_le _ x (Finset.mem_filter.mpr ⟨p,i⟩))
  have vw : v ∈ s.filter (fun x => u < x) :=
    Finset.mem_filter.mpr ⟨pv,by exact_mod_cast tu.trans tv⟩
  have en : next s u = v := by
    unfold next
    rw [dite_eq_left (show (s.filter (fun x => u < x)).Nonempty from ⟨v,vw⟩)]
    refine le_antisymm (Finset.min'_le _ _ vw) ?_
    obtain ⟨g,t⟩ := Finset.mem_filter.mp (Finset.min'_mem _ ⟨v,vw⟩)
    exact (r _ g).resolve_left t.not_ge
  let b := (u+v)/2
  have mem : b ∈ samples s := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,pu,by rw [en]⟩)
  have low : -(d:ℝ) ≤ u := by
    have q := Finset.le_max' (s.filter fun x : ℚ => (x:ℝ) < a) (-d)
      (Finset.mem_filter.mpr ⟨l,lt_of_le_of_ne (by rw [Rat.cast_neg];exact (abs_le.mp k).1) (bad _ l)⟩)
    exact_mod_cast q
  have high : (v:ℝ) ≤ d := by
    have q := Finset.min'_le (s.filter fun x : ℚ => a < (x:ℝ)) d
      (Finset.mem_filter.mpr ⟨h,lt_of_le_of_ne (abs_le.mp k).2 (bad _ h).symm⟩)
    exact_mod_cast q
  have form : (b:ℝ) = ((u:ℝ)+v)/2 := by simp [b]
  refine ⟨b,mem,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  intro x p
  rcases r x p with t|t
  · have k' : (x:ℝ) ≤ u := by exact_mod_cast t
    constructor <;> constructor <;> intro <;> linarith
  have k' : (v:ℝ) ≤ x := by exact_mod_cast t
  constructor <;> constructor <;> intro <;> linarith

end VertexDecision.DiskSection.Angle

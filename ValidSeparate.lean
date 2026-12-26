import ValidExpose

noncomputable section
namespace Flare
open Sections Elimination
open scoped Classical

variable {V F : Type} [Fintype V] [Fintype F] {pos : V → V3} {uses : F → V → Prop}
  {adj : V → V → Prop}

theorem PolyhedralSphere.separates (s : PolyhedralSphere (FaceOn pos uses) pos uses adj)
    {f g : F} (h : f ≠ g) :
    ∃ l : Form, (∀ x, uses f x → 0 ≤ l.atPt (pos x) ∧ (l.atPt (pos x) = 0 → uses g x)) ∧
      (∀ x, uses g x → l.atPt (pos x) ≤ 0) := by
  obtain ⟨u,k⟩ := s.exposes h
  have nn (p) (hp : Hull (FaceOn pos uses f) p) : 0 ≤ u.atPt p := by
    refine (Hull.high (q := fun _ => True) u ?_ hp).1
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨(k _ hi).1,fun _ => trivial⟩
  have inter (p) (hp : Hull (FaceOn pos uses f) p) (hq : Hull (FaceOn pos uses g) p) :
      u.atPt p = 0 := by
    refine le_antisymm (Hull.low u ?_ ((s.proper f g p).mp ⟨hp,hq⟩)) (nn _ hp)
    rintro _ ⟨⟨i,hi,rfl⟩,j,hj,e⟩
    obtain rfl := s.distinct e
    exact ((k _ hi).2.mpr hj).le
  let xs (a : F) := Finset.univ.toList.filter (fun i => decide (uses a i))
  have mem (a : F) (i : V) : i ∈ xs a ↔ uses a i := by simp [xs]
  let r (i : V) : Row := ⟨decide (¬uses g i),⟨(pos i).1,(pos i).2.1,(pos i).2.2,1⟩⟩
  let t (i : V) : Row := ⟨false,⟨-(pos i).1,-(pos i).2.1,-(pos i).2.2,-1⟩⟩
  have er (i : V) (l : Form) : (r i).eval l = l.atPt (pos i) := by
    simp [r,Row.eval,Form.atPt]
    ring
  have et (i : V) (l : Form) : (t i).eval l = -l.atPt (pos i) := by
    simp [t,Row.eval,Form.atPt]
    ring
  obtain ⟨l,a⟩ := feasible (mass_closed nn) (mass_ok inter) ((xs f).map r ++ (xs g).map t) (by
    intro i hi
    rcases List.mem_append.mp hi with b|b
    · obtain ⟨j,y,rfl⟩ := List.mem_map.mp b
      obtain ⟨z,hz⟩ := s.occupied g
      have hj := (mem _ _).mp y
      refine ⟨pos j,pos z,1,0,.vertex ⟨j,hj,rfl⟩,.vertex ⟨z,hz,rfl⟩,zero_le_one,le_rfl,?_,?_⟩
      · intro st
        have ng : ¬uses g j := of_decide_eq_true st
        rw [one_mul]
        exact lt_of_le_of_ne (k _ hj).1 (fun e => ng ((k _ hj).2.mp e.symm))
      intro l
      simp [er]
    obtain ⟨j,y,rfl⟩ := List.mem_map.mp b
    obtain ⟨z,hz⟩ := s.occupied f
    have hj := (mem _ _).mp y
    refine ⟨pos z,pos j,0,1,.vertex ⟨z,hz,rfl⟩,.vertex ⟨j,hj,rfl⟩,le_rfl,zero_le_one,?_,?_⟩
    · simp [t]
    intro l
    simp [et])
  refine ⟨l,?_,?_⟩
  · intro x hx
    have b := a (r x) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,(mem _ _).mpr hx,rfl⟩)))
    rw [er] at b
    refine ⟨b.1,fun e => ?_⟩
    by_contra ng
    exact (b.2 (decide_eq_true ng)).ne' e
  intro x hx
  have b := a (t x) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,(mem _ _).mpr hx,rfl⟩)))
  rw [et] at b
  exact neg_nonneg.mp b.1

end Flare

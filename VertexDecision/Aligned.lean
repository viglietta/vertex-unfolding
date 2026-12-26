import VertexDecision.Plates

noncomputable section
namespace VertexDecision.Lock
open Flare

variable {A B : Set V2} {x y p : V2} {s q t : ℝ}

def delta (s : ℝ) := s^2/1000
def grade (s : ℝ) := s+delta s
def level (q : ℝ) (x : V2) := x.2+q*x.1

def Supported (s : ℝ) (own : Bool) (x : V2) :=
  0 ≤ level s x ∧ -delta s ≤ level (-grade s) x ∧
    (if own then eta s else 0) - 5*delta s/4 ≤ level (grade s) x

def down (s : ℝ) (x : V2) : V2 :=
  ((-s*x.1+x.2)/(1+s^2),(-x.1-s*x.2)/(1+s^2))

def flipX (x : V2) : V2 := (-x.1,x.2)

def smallTag (s : ℝ) := (fun x => short s + down s x) '' tagNine (2*s) ((delta s)^2)
def largeTag (s : ℝ) := (fun x => long s + flipX (down s x)) '' tagNine (2*s) ((delta s)^2)
def opposite (A : Set V2) := Neg.neg '' A

theorem grade_range (pos : 0 < s) (sm : s ≤ 1/10000) :
    0 < delta s ∧ delta s ≤ s/100 ∧ 0 < grade s ∧ grade s ≤ 1/1000 ∧
    0 < eta s ∧ eta s ≤ delta s/100 ∧ eta s = tau s * delta s := by
  have k : s^2 ≤ s := by nlinarith
  have m : s^4 ≤ s^2 := by nlinarith [sq_nonneg s]
  unfold grade tau eta delta
  exact ⟨by positivity,by linarith,by positivity,by linarith,by positivity,
    by linarith [sq_nonneg s],by ring⟩

theorem down_dist (s : ℝ) (x y : V2) :
    (1+s^2)*sq2 (down s x-down s y) = sq2 (x-y) := by
  have den : 0 < 1+s^2 := by positivity
  simp [down,sq2,dot2]
  field_simp
  ring

theorem small_copy (s : ℝ) : TagCopy s ((delta s)^2) (short s) (smallTag s) := by
  refine ⟨fun x => short s+down s x,by simp [down],Set.Subset.rfl,?_⟩
  intro x _ y _
  simpa using down_dist s x y

theorem large_copy (s : ℝ) : TagCopy s ((delta s)^2) (long s) (largeTag s) := by
  refine ⟨fun x => long s+flipX (down s x),by simp [down,flipX],Set.Subset.rfl,?_⟩
  intro x _ y _
  simp only [add_sub_add_left_eq_sub]
  rw [← down_dist s x y]
  congr 1
  simp [sq2,dot2,flipX]
  ring

theorem opposite_copy (s : ℝ) :
    TagCopy s ((delta s)^2) (-(short s)) (opposite (smallTag s)) := by
  obtain ⟨f,e,d,a⟩ := small_copy s
  refine ⟨fun x => -f x,by simp [e],?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,d ⟨x,hx,rfl⟩,rfl⟩
  · intro x hx y hy
    rw [← a x hx y hy]
    congr 1
    simp [sq2,dot2]
    ring

theorem tag_box (pos : 0 < s) (sm : s ≤ 1/10000)
    (hx : x ∈ tagNine (2*s) ((delta s)^2)) :
    x.1 ≤ 2*s ∧ |x.2| ≤ 2*s ∧ |x.2| ≤ 5*x.1 := by
  obtain ⟨d,ds,_,_,_,_,_⟩ := grade_range pos sm
  have k : (delta s)^2 ≤ 1/1000 := by nlinarith
  have m := mul_le_mul_of_nonneg_right k pos.le
  have n := mul_nonneg (sq_nonneg (delta s)) pos.le
  simp only [tagNine,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Prod.fst_zero,Prod.snd_zero,abs_le] <;>
    exact ⟨by linarith,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem down_bound (pos : 0 < s) (sm : s ≤ 1/10000)
    (hx : x ∈ tagNine (2*s) ((delta s)^2)) :
    |(down s x).1| ≤ 1/100 ∧ -2*s ≤ level s (down s x) ∧
      level (-grade s) (down s x) ≤ 0 := by
  obtain ⟨_,_,g,gs,_,_,_⟩ := grade_range pos sm
  obtain ⟨cap,box,wedge⟩ := tag_box pos sm hx
  have p : 0 ≤ x.1 := by linarith [abs_nonneg x.2]
  have den : 0 < 1+s^2 := by positivity
  refine ⟨?_,?_,?_⟩
  · obtain ⟨l,r⟩ := abs_le.mp box
    simp only [down,abs_le,le_div_iff₀ den,div_le_iff₀ den]
    constructor <;> nlinarith
  · have e : level s (down s x) = -x.1 := by
      simp [down,level]
      field_simp
      ring
    rw [e]
    linarith
  · have k : s*grade s ≤ 1/100 := by nlinarith
    have low := (abs_le.mp wedge).1
    have a := mul_le_mul_of_nonneg_right k p
    have b := mul_le_mul_of_nonneg_left low (add_pos pos g).le
    have c := mul_le_mul_of_nonneg_right (add_le_add sm gs) p
    simp only [down,level]
    field_simp
    linarith

private theorem small_bounds (pos : 0 < s) (sm : s ≤ 1/10000) (hx : x ∈ smallTag s) :
    99/100 ≤ x.1 ∧ x.1 ≤ 101/100 ∧ 0 ≤ level s x ∧ level (-grade s) x ≤ -delta s := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨z,e,f⟩ := down_bound pos sm hv
  obtain ⟨l,r⟩ := abs_le.mp z
  simp only [level,short,grade,Prod.fst_add,Prod.snd_add] at e f ⊢
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem large_bounds (pos : 0 < s) (sm : s ≤ 1/10000) (hx : x ∈ largeTag s) :
    x.1 ≤ -6/5 ∧ delta s ≤ level (-grade s) x ∧
    level (grade s) x ≤ eta s-5*delta s/4 := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨z,e,f⟩ := down_bound pos sm hv
  obtain ⟨d,ds,_,_,h,_,_⟩ := grade_range pos sm
  obtain ⟨l,r⟩ := abs_le.mp z
  have a := mul_le_mul_of_nonneg_left l d.le
  simp only [level,long,flipX,grade,Prod.fst_add,Prod.snd_add] at e f ⊢
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem vertical (l : ∀ z ∈ A, z.1 ≤ t) (r : ∀ z ∈ B, t ≤ z.1) : Apart A B := by
  right; right
  exact ⟨E,t,by simp [E],by simpa [E,dot2] using l,by simpa [E,dot2] using r⟩

private theorem sloped (l : ∀ z ∈ A, level q z ≤ t) (r : ∀ z ∈ B, t ≤ level q z) :
    Apart A B := by
  right; right
  exact ⟨(q,1),t,by simp,by simpa [level,dot2,add_comm] using l,
    by simpa [level,dot2,add_comm] using r⟩

private theorem rev (ab : Apart A B) : Apart B A :=
  (separation_iff _ _).mp ((separation_iff _ _).mpr ab).symm

private theorem neg_level (q : ℝ) (z : V2) : level q (-z) = -level q z := by
  simp [level]
  ring

theorem aligned (pos : 0 < s) (sm : s ≤ 1/10000)
    (a : ∀ x ∈ A, Supported s true x) (b : ∀ y ∈ B, Supported s false y) :
    let C := opposite B
    let K := smallTag s
    let L := opposite K
    let M := largeTag s
    Apart C A ∧ Apart A K ∧ Apart C L ∧ Apart A M ∧
    Apart K C ∧ Apart L A ∧ Apart M C ∧ Apart K L ∧ Apart M K ∧ Apart M L := by
  simp only [Supported,ite_true] at a
  have X (z : V2) (h : z ∈ opposite B) : level s z ≤ 0 ∧ level (-grade s) z ≤ delta s := by
    obtain ⟨y,hy,rfl⟩ := h
    rw [neg_level,neg_level]
    exact ⟨neg_nonpos.mpr (b _ hy).1,by linarith [(b _ hy).2.1]⟩
  have L (z : V2) (h : z ∈ opposite (smallTag s)) :
      -101/100 ≤ z.1 ∧ z.1 ≤ -99/100 ∧ level s z ≤ 0 ∧ delta s ≤ level (-grade s) z := by
    obtain ⟨y,hy,rfl⟩ := h
    obtain ⟨l,r,t,k⟩ := small_bounds pos sm hy
    rw [neg_level,neg_level,Prod.fst_neg]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have K := fun z hz => small_bounds pos sm (x := z) hz
  have M := fun z hz => large_bounds pos sm (x := z) hz
  have l := fun z hz => (X z hz).1
  have r := fun z hz => (X z hz).2
  have above := fun z hz => (a z hz).1
  refine ⟨sloped l above,rev (sloped (q := -grade s) (t := -delta s)
      (fun z hz => (K z hz).2.2.2) (fun z hz => (a z hz).2.1)),
    sloped r (fun z hz => (L z hz).2.2.2),
    rev (sloped (q := grade s) (t := eta s-5*delta s/4)
      (fun z hz => (M z hz).2.2) (fun z hz => (a z hz).2.2)),
    rev (sloped l (fun z hz => (K z hz).2.2.1)),
    sloped (fun z hz => (L z hz).2.2.1) above,
    rev (sloped r (fun z hz => (M z hz).2.1)),?_,?_,?_⟩
  · exact rev (vertical (t := 0) (fun z hz => by linarith [(L z hz).2.1])
      (fun z hz => by linarith [(K z hz).1]))
  · exact vertical (t := 0) (fun z hz => by linarith [(M z hz).1])
      (fun z hz => by linarith [(K z hz).1])
  · exact vertical (t := -11/10) (fun z hz => by linarith [(M z hz).1])
      (fun z hz => by linarith [(L z hz).1])

end VertexDecision.Lock

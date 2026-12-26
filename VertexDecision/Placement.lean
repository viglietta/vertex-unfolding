import VertexDecision.Shoulder

noncomputable section
namespace VertexDecision.Lock
open Flare
open VertexDecision.Slide (Split Axes)

variable {A K S : Set V2} {p u v a b c z : V2} {s r h : ℝ}

def place (u v z : V2) := z.1 • u + z.2 • v

theorem expand (axes : Axes u v) (z : V2) :
    place u v (dot2 u z,dot2 v z) = z := by
  have step (w : V2) :
      dot2 (place u v (dot2 u z,dot2 v z)) w = dot2 z w := by
    have k := axes.square (z+w)
    have i := axes.square z
    have j := axes.square w
    simp only [sq2,dot2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,place] at k i j ⊢
    linear_combination (k-i-j)/2
  exact Prod.ext (by simpa [E,dot2] using step E) (by simpa [N,dot2] using step N)

theorem signs (axes : Axes u v) : v = perp u ∨ v = -perp u := by
  obtain ⟨a,b,c⟩ := axes
  have unit : (det u v)^2 = 1 := by
    calc
      _ = sq2 u * sq2 v - (dot2 u v)^2 := by unfold det sq2 dot2; ring
      _ = _ := by rw [a,b,c]; ring
  have dir : v = det u v • perp u := by
    simp only [sq2,dot2] at a c
    apply Prod.ext <;> simp [det,perp]
    · linear_combination -v.1 * a + u.1 * c
    · linear_combination -v.2 * a + u.2 * c
  have cases : det u v = 1 ∨ det u v = -1 := by
    have k : (det u v-1)*(det u v+1) = 0 := by linarith
    rcases mul_eq_zero.mp k with e|e
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases cases with h|h
  · left
    simpa only [h,one_smul] using dir
  · right
    simpa only [h,neg_smul,one_smul] using dir

def Rigid (S : Set V2) (f : V2 → V2) :=
  ∀ x ∈ S, ∀ y ∈ S, sq2 (f x-f y) = sq2 (x-y)

theorem orientation {f : V2 → V2} (rigid : Rigid S f)
    (o : 0 ∈ S) (l : a ∈ S) (r : b ∈ S) (d : det a b ≠ 0) :
    ∃ u v, Axes u v ∧ ∀ x ∈ S, f x = f 0 + place u v x := by
  let q x := f x-f 0
  have dot (x : V2) (hx : x ∈ S) (y : V2) (hy : y ∈ S) :
      dot2 (q x) (q y) = dot2 x y := by
    have g := rigid x hx y hy
    have i := rigid x hx 0 o
    have j := rigid y hy 0 o
    simp only [q,sq2,dot2,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero] at g i j ⊢
    linear_combination (i+j-g)/2
  let u := (det a b)⁻¹ • (b.2 • q a - a.2 • q b)
  let v := (det a b)⁻¹ • (a.1 • q b - b.1 • q a)
  have lin (i j : ℝ) (x y z : V2) :
      dot2 ((det a b)⁻¹ • (i • x-j • y)) z =
        (i*dot2 x z-j*dot2 y z)/(det a b) := by
    simp [dot2,div_eq_mul_inv]; ring
  have sym (x y : V2) : dot2 x y = dot2 y x := by unfold dot2; ring
  have left (x : V2) (hx : x ∈ S) : dot2 u (q x) = x.1 := by
    unfold u
    rw [lin,dot _ l _ hx,dot _ r _ hx,div_eq_iff d]
    unfold dot2 det
    ring
  have right (x : V2) (hx : x ∈ S) : dot2 v (q x) = x.2 := by
    unfold v
    rw [lin,dot _ r _ hx,dot _ l _ hx,div_eq_iff d]
    unfold dot2 det
    ring
  have uu : sq2 u = 1 := by
    change dot2 ((det a b)⁻¹ • (b.2 • q a - a.2 • q b)) u = _
    rw [lin,sym _ u,sym (q b) u,left _ l,left _ r,div_eq_iff d]
    unfold det
    ring
  have vv : sq2 v = 1 := by
    change dot2 ((det a b)⁻¹ • (a.1 • q b - b.1 • q a)) v = _
    rw [lin,sym _ v,sym (q a) v,right _ r,right _ l,div_eq_iff d]
    unfold det
    ring
  have uv : dot2 u v = 0 := by
    change dot2 ((det a b)⁻¹ • (b.2 • q a - a.2 • q b)) v = _
    rw [lin,sym _ v,sym (q b) v,right _ l,right _ r,div_eq_iff d]
    ring
  have axes : Axes u v := ⟨uu,vv,uv⟩
  refine ⟨u,v,axes,?_⟩
  intro x hx
  have eq := expand axes (q x)
  rw [left _ hx,right _ hx] at eq
  rw [eq]
  exact (add_sub_cancel _ _).symm

def tagNine (r h : ℝ) : Set V2 :=
  {0, (20*r/99,r), (20*r/99,-r), (r/2,r), (r/2,-r), (r,r/3), (r,-(r/3)),
     ((10/99-h)*r,r/2),((10/99-h)*r,-(r/2))}

def TagCopy (s h : ℝ) (p : V2) (K : Set V2) :=
  ∃ g : V2 → V2, g 0 = p ∧ g '' tagNine (2*s) h ⊆ K ∧
    ∀ x ∈ tagNine (2*s) h, ∀ y ∈ tagNine (2*s) h,
      (1+s^2)*sq2 (g x - g y) = sq2 (x-y)

private theorem frame_sq (axes : Axes u v) (x : V2) :
    sq2 (frame s u v x) = (1+s^2)*sq2 x := by
  rw [← axes.square x]
  simp [frame,sq2,dot2,axis]
  ring

theorem TagCopy.orientation (copy : TagCopy s h p K) (axes : Axes u v) (pos : 0 < s) :
    ∃ a, sq2 a = 1 ∧ TagPoints K p (lift s u v a) (lift s u v (perp a)) (2*s) := by
  obtain ⟨g,origin,image,dist⟩ := copy
  let S := tagNine (2*s) h
  let q x := frame s u v (g x-p)
  have rigid : Rigid S q := by
    intro x hx y hy
    have diff : q x-q y = frame s u v (g x-g y) := by
      apply Prod.ext <;> simp [q,frame,dot2] <;> ring
    rw [diff,frame_sq axes,dist x hx y hy]
  have org : q 0 = 0 := by simp [q,origin,frame,dot2]
  have o : 0 ∈ S := by simp [S,tagNine]
  have l : (2*s,2*s/3) ∈ S := by simp [S,tagNine]
  have r : (2*s,-(2*s/3)) ∈ S := by simp [S,tagNine]
  have d : det (2*s,2*s/3) (2*s,-(2*s/3)) ≠ 0 := by
    apply ne_of_lt
    simp only [det]
    nlinarith [sq_pos_of_pos pos]
  obtain ⟨a,b,ab,f⟩ := Lock.orientation rigid o l r d
  have build (x : V2) (hx : x ∈ S) :
      atXY p (lift s u v a) (lift s u v (perp a)) (dot2 a (place a b x))
        (det a (place a b x)) ∈ K := by
    have e := f x hx
    rw [org,zero_add] at e
    rw [← e,inverse axes ab.first]
    exact image ⟨_,hx,rfl⟩
  have pair (x y : ℝ) (hp : (x,y) ∈ S) (hm : (x,-y) ∈ S) :
      Pair K p (lift s u v a) (lift s u v (perp a)) x y := by
    have i := build _ hp
    have j := build _ hm
    have aa := ab.first
    simp only [sq2,dot2] at aa
    have pure (t : ℝ) :
        dot2 a (place a (perp a) (x,t)) = x ∧ det a (place a (perp a) (x,t)) = t := by
      constructor <;> simp [place,perp,det,dot2]
      · linear_combination x * aa
      · linear_combination t * aa
    rcases signs ab with e|e
    · rw [e,(pure _).1,(pure _).2] at i j
      exact ⟨i,j⟩
    · have rev (t : ℝ) : place a (-perp a) (x,t) = place a (perp a) (x,-t) := by
        simp [place]
      rw [e,rev,(pure _).1,(pure _).2] at i j
      rw [neg_neg] at j
      exact ⟨j,i⟩
  refine ⟨a,ab.first,?_,?_,?_,?_⟩
  · rw [← origin]
    exact image ⟨_,o,rfl⟩
  · apply pair <;> simp [S,tagNine]
  · apply pair <;> simp [S,tagNine]
  · exact pair _ _ l r

end VertexDecision.Lock

import VertexDecision.Lock
import VertexDecision.Slide

noncomputable section
namespace VertexDecision.Lock
open Flare
open VertexDecision.Slide (Split Axes)

def atXY (p d e : V2) (x y : ℝ) := p + x • d + y • e

def Pair (K : Set V2) (p d e : V2) (x y : ℝ) :=
  atXY p d e x y ∈ K ∧ atXY p d e x (-y) ∈ K

variable {A B K : Set V2} {p d e a b c z : V2} {x y t r s : ℝ}

structure TagPoints (K : Set V2) (p d e : V2) (r : ℝ) : Prop where
  origin : p ∈ K
  near : Pair K p d e (20*r/99) r
  middle : Pair K p d e (r/2) r
  outer : Pair K p d e r (r/3)

private theorem interp {u v : ℝ} (ck : Convex ℝ K)
    (h : atXY p d e x y ∈ K) (k : atXY p d e u v ∈ K)
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    atXY p d e ((1-t)*x+t*u) ((1-t)*y+t*v) ∈ K := by
  have m := ck h k (sub_nonneg.mpr hi) lo (sub_add_cancel _ _)
  convert m using 1
  apply Prod.ext <;> simp [atXY] <;> ring

private theorem Pair.between (ck : Convex ℝ K) (h : Pair K p d e x y)
    (bound : |t| < y) : atXY p d e x t ∈ K := by
  obtain ⟨l,u⟩ := abs_lt.mp bound
  have den : 0 < 2*y := by linarith
  have hy : 0 < y := by linarith
  let k := (t+y)/(2*y)
  have m := interp ck h.2 h.1 (show 0 ≤ k from div_nonneg (by linarith) den.le)
    (show k ≤ 1 from (div_le_iff₀ den).mpr (by linarith))
  rw [show (1-k)*x+k*x = x by ring,show (1-k)*(-y)+k*y = t by
    dsimp [k]; field_simp; ring] at m
  exact m

private theorem Pair.interp {u v : ℝ} (ck : Convex ℝ K)
    (h : Pair K p d e x y) (k : Pair K p d e u v)
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    Pair K p d e ((1-t)*x+t*u) ((1-t)*y+t*v) := by
  refine ⟨Lock.interp ck h.1 k.1 lo hi, ?_⟩
  rw [show -((1-t)*y+t*v) = (1-t)*(-y)+t*(-v) by ring]
  exact Lock.interp ck h.2 k.2 lo hi

theorem TagPoints.contains (ck : Convex ℝ K) (pts : TagPoints K p d e r)
    (pos : 0 < r) (wedge : 20*|y| < 99*x) (cap : x < r)
    (side : |y| < r) (diag : 4*x+3*|y| < 5*r) :
    atXY p d e x y ∈ K := by
  by_cases first : x ≤ 20*r/99
  · let a := 99*x/(20*r)
    have zero : Pair K p d e 0 0 := by simpa [Pair,atXY] using pts.origin
    have l : 0 ≤ a := div_nonneg (by linarith [abs_nonneg y]) (by positivity)
    have u : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < 20*r)).mpr (by linarith)
    have line := Pair.interp ck zero pts.near l u
    rw [show (1-a)*0+a*(20*r/99)=x by dsimp [a]; field_simp; ring,
      show (1-a)*0+a*r=99*x/20 by dsimp [a]; field_simp; ring] at line
    exact Pair.between ck line (by linarith)
  by_cases mid : x ≤ r/2
  · let a := (198*x-40*r)/(59*r)
    have l : 0 ≤ a := div_nonneg (by linarith) (by positivity)
    have u : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < 59*r)).mpr (by linarith)
    have line := Pair.interp ck pts.near pts.middle l u
    rw [show (1-a)*(20*r/99)+a*(r/2)=x by dsimp [a]; field_simp; ring,
      show (1-a)*r+a*r=r by ring] at line
    exact Pair.between ck line side
  let a := (2*x-r)/r
  have l : 0 ≤ a := div_nonneg (by linarith) pos.le
  have u : a ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have line := Pair.interp ck pts.middle pts.outer l u
  rw [show (1-a)*(r/2)+a*r=x by dsimp [a]; field_simp; ring,
      show (1-a)*r+a*(r/3)=(5*r-4*x)/3 by dsimp [a]; field_simp; ring] at line
  exact Pair.between ck line (by linarith)

def dir (s : ℝ) (u v : V2) := s • u - v

def lift (s : ℝ) (u v a : V2) :=
  ((1+s^2)⁻¹ : ℝ) • (a.1 • axis s u v + a.2 • dir s u v)

def perp (a : V2) : V2 := (-a.2,a.1)

variable {u v : V2}

private theorem basis_expand (h : Axes u v) (x : V2) :
    dot2 u x • u + dot2 v x • v = x := by
  have prove (w : V2) :
      dot2 (dot2 u x • u + dot2 v x • v) w = dot2 x w := by
    have k := h.square (x+w)
    have i := h.square x
    have j := h.square w
    simp only [sq2,dot2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at k i j ⊢
    linear_combination (k-i-j)/2
  exact Prod.ext (by simpa only [E,dot2,mul_one,mul_zero,add_zero] using prove E)
    (by simpa only [N,dot2,mul_one,mul_zero,zero_add] using prove N)

theorem inverse (h : Axes u v) (ha : sq2 a = 1) (x : V2) :
    atXY p (lift s u v a) (lift s u v (perp a)) (dot2 a (frame s u v (x-p)))
      (det a (frame s u v (x-p))) = x := by
  let b := frame s u v (x-p)
  have q : dot2 a b • a + det a b • perp a = b := by
    simp only [sq2,dot2] at ha
    apply Prod.ext <;> simp only [dot2,det,perp,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · linear_combination b.1 * ha
    · linear_combination b.2 * ha
  have lin (i j : ℝ) :
      i • lift s u v a + j • lift s u v (perp a) =
      lift s u v (i • a + j • perp a) := by
    apply Prod.ext <;> simp [lift,perp] <;> ring
  change atXY p _ _ (dot2 a b) (det a b) = x
  rw [atXY,add_assoc,lin,q]
  have eq : lift s u v b = x-p := by
    calc
      _ = dot2 u (x-p) • u + dot2 v (x-p) • v := by
        have pos : 0 < 1+s^2 := by positivity
        apply Prod.ext <;> simp [b,frame,lift,axis,dir,dot2] <;> field_simp <;> ring
      _ = _ := basis_expand h (x-p)
  rw [eq,add_sub_cancel]

theorem within_interior (h : Axes u v) (ha : sq2 a = 1)
    (ck : Convex ℝ K) (pts : TagPoints K p (lift s u v a) (lift s u v (perp a)) r)
    (pos : 0 < r) (mem : Within a r (frame s u v (z-p))) :
    z ∈ interior K := by
  let S : Set V2 := {x | Within a r (frame s u v (x-p))}
  have openS : IsOpen S := by
    change IsOpen {x | Within a r (frame s u v (x-p))}
    unfold Within
    simp only [Set.ofPred_and]
    exact IsOpen.inter (isOpen_lt (by unfold det frame dot2; fun_prop)
      (by unfold frame dot2; fun_prop)) (IsOpen.inter (isOpen_lt
      (by unfold frame dot2; fun_prop) continuous_const) (IsOpen.inter
      (isOpen_lt (by unfold det frame dot2; fun_prop) continuous_const)
      (isOpen_lt (by unfold det frame dot2; fun_prop) continuous_const)))
  apply interior_maximal _ openS (show z ∈ S from mem)
  intro x hx
  obtain ⟨a1,a2,a3,a4⟩ := hx
  have k := pts.contains ck pos a1 a2 a3 a4
  rw [inverse h ha] at k
  exact k

def Bevel (A : Set V2) (p u v : V2) (s τ η : ℝ) :=
  p - τ • u - (τ*s+η) • v ∈ A ∧
  ∃ a b : ℝ, 0 < a ∧ a/10 ≤ b ∧ b ≤ 3*a/2 ∧ p + a • u + b • v ∈ A

structure Attachment (A K : Set V2) (p u v a : V2) (s τ η : ℝ) : Prop where
  sep : Split A K
  axes : Axes u v
  center : p ∈ A
  bevel : Bevel A p u v s τ η
  orientation : sq2 a = 1
  points : TagPoints K p (lift s u v a) (lift s u v (perp a)) (2*s)

private theorem limits {τ η k l X Y : ℝ}
    (hs : 0 < s) (sm : s ≤ 1/10000)
    (tr : 0 < τ) (tiny : 0 < η) (te : η ≤ τ/100)
    (k0 : 0 < k) (k1 : k/10 ≤ l) (k2 : l ≤ 3*k/2)
    (nz : X^2+Y^2 = 1)
    (front : -τ*X-(τ*s+η)*Y ≤ 0) (back : k*X+l*Y ≤ 0) :
    0 ≤ X+s*Y ∧ X+s*Y ≤ 2*(s*X-Y) ∧ 0 < s*X-Y := by
  have neg : Y < 0 := by
    by_contra! hp
    have xlo : 0 ≤ X+Y/50 := by
      apply nonneg_of_mul_nonneg_right _ tr
      linarith only [front,mul_le_mul_of_nonneg_right te hp,
        mul_le_mul_of_nonneg_right sm (mul_nonneg tr.le hp),mul_nonneg tr.le hp]
    have xhi : X+Y/10 ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ k0
      linarith only [back,mul_le_mul_of_nonneg_right k1 hp]
    have y0 : Y = 0 := by linarith
    have x0 : X = 0 := by linarith
    simp [x0,y0] at nz
  have first : 0 ≤ X+s*Y := by
    apply nonneg_of_mul_nonneg_right _ tr
    linarith only [front,mul_neg_of_pos_of_neg tiny neg]
  have mid : 0 ≤ X := by linarith [mul_neg_of_pos_of_neg hs neg]
  have upper : X ≤ -(3/2)*Y := by
    apply le_of_mul_le_mul_left _ k0
    linarith only [back,mul_le_mul_of_nonpos_right k2 neg.le]
  exact ⟨first, by linarith [mul_nonneg hs.le mid,mul_neg_of_pos_of_neg hs neg],
    by linarith [mul_nonneg hs.le mid]⟩

variable {τ η : ℝ}

private theorem tag_support (n : V2) (r : ℝ)
    (pos : 0 < r)
    (pts : TagPoints K p (lift s u v a) (lift s u v (perp a)) r)
    (h : ∀ z ∈ K, dot2 n p ≤ dot2 n z) :
    let X := dot2 n u + s*dot2 n v
    let Y := s*dot2 n u-dot2 n v
    0 ≤ 20*(X*a.1+Y*a.2)-99*(Y*a.1-X*a.2) ∧
    0 ≤ 20*(X*a.1+Y*a.2)+99*(Y*a.1-X*a.2) := by
  have l := h _ pts.near.1
  have m := h _ pts.near.2
  have eq (b : V2) :
      dot2 n (lift s u v b) = (b.1*(dot2 n u + s*dot2 n v) +
        b.2*(s*dot2 n u-dot2 n v)) / (1+s^2) := by
    simp [dot2,lift,axis,dir]; ring
  have line (i j : ℝ) :
      dot2 n (atXY p (lift s u v a) (lift s u v (perp a)) i j) =
      dot2 n p + i*dot2 n (lift s u v a) + j*dot2 n (lift s u v (perp a)) := by
    simp [dot2,atXY]; ring
  rw [line,eq,eq] at l m
  have den : 0 < 1+s^2 := by positivity
  simp only [perp] at l m
  dsimp only
  constructor
  · apply nonneg_of_mul_nonneg_right _ pos
    field_simp at m
    linarith only [m]
  · apply nonneg_of_mul_nonneg_right _ pos
    field_simp at l
    linarith only [l]

theorem Attachment.aperture (attach : Attachment A K p u v a s τ η)
    (hs : 0 < s) (sm : s ≤ 1/10000) (tr : 0 < τ)
    (tiny : 0 < η) (te : η ≤ τ/100) : Tag a := by
  obtain ⟨n,normal,ineq⟩ := attach.sep.normal
  have sup (x : V2) (hx : x ∈ A) : dot2 n x ≤ dot2 n p :=
    ineq x hx p attach.points.origin
  have lo := sup _ attach.bevel.1
  obtain ⟨k,l,k0,k1,k2,pt⟩ := attach.bevel.2
  have hi := sup _ pt
  have front : -τ*dot2 n u-(τ*s+η)*dot2 n v ≤ 0 := by
    simp only [dot2,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at lo ⊢
    linarith only [lo]
  have back : k*dot2 n u+l*dot2 n v ≤ 0 := by
    simp only [dot2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hi ⊢
    linarith only [hi]
  obtain ⟨lx,hx,hy⟩ := limits hs sm tr tiny te k0 k1 k2
    ((attach.axes.square n).trans normal) front back
  obtain ⟨r,t⟩ := tag_support n (2*s) (by positivity) attach.points (ineq p attach.center)
  exact tag_of_separation attach.orientation (Or.inr hy.ne') (neg_nonpos.mpr lx)
    (sub_nonpos.mpr hx) r t

theorem Attachment.inside (attach : Attachment A K p u v a s τ η)
    (hs : 0 < s) (mem : Within a (2*s) (frame s u v (z-p))) :
    z ∈ interior K :=
  within_interior attach.axes attach.orientation attach.sep.right attach.points
    (by positivity) mem

structure Bond (s τ η : ℝ) (U V a b w : V2) (A B K L M : Set V2) : Prop where
  tiles : Split B A
  pivotA : 0 ∈ A
  pivotB : 0 ∈ B
  longA : ((5/4 : ℝ)-τ) • axis s (-E) N ∈ A
  longB : (5/4 : ℝ) • axis s (-U) V ∈ B
  shortA : Attachment A K (axis s E N) E N a s τ η
  shortB : Attachment B L (axis s U V) U V b s τ η
  extra : Attachment A M ((5/4:ℝ) • axis s (-E) N + η • N) (-E) N w s τ η
  first : Disjoint (interior K) (interior B)
  second : Disjoint (interior L) (interior A)
  third : Disjoint (interior M) (interior B)
  pair : Disjoint (interior K) (interior L)

private theorem radius {D : Set V2} {u : V2} (conv : Convex ℝ D) (org : 0 ∈ D)
    (point : r • u ∈ D) (hr : 1 ≤ r) (ht : 0 < t) (tu : t ≤ 1) : t • u ∈ D := by
  have pos : 0 < r := by linarith
  have k : t/r ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos ht pos).le,(div_le_one pos).mpr (tu.trans hr)⟩
  have g := conv.add_smul_sub_mem org point k
  rw [sub_zero,zero_add,smul_smul,div_mul_cancel₀ _ pos.ne'] at g
  exact g

variable {U V w : V2} {L M : Set V2}

theorem Bond.support (H : Bond s τ η U V a b w A B K L M) (bound : τ ≤ 1/4) :
    ∃ n : V2, Separated s τ η U V n := by
  obtain ⟨n,norm,ineq⟩ := H.tiles.normal
  have zero : dot2 n 0 = 0 := by simp [dot2]
  have lo (x : V2) (hx : x ∈ A) : 0 ≤ dot2 n x := zero ▸ ineq 0 H.pivotB x hx
  have hi (x : V2) (hx : x ∈ B) : dot2 n x ≤ 0 := zero ▸ ineq x hx 0 H.pivotA
  have a0 := radius H.tiles.right H.pivotA H.longA (by linarith) zero_lt_one le_rfl
  have b0 := radius H.tiles.left H.pivotB H.longB (by norm_num) zero_lt_one le_rfl
  rw [one_smul] at a0 b0
  have eq (u v : V2) : shoulder s τ η u v = axis s u v - τ • u - (τ*s+η) • v := by
    apply Prod.ext <;> simp [shoulder,axis] <;> ring
  refine ⟨n,?_,lo _ a0,lo _ H.shortA.center,?_,hi _ b0,hi _ H.shortB.center,?_⟩
  · intro bad
    simp [bad,sq2,dot2] at norm
  · rw [eq]
    exact lo _ H.shortA.bevel.1
  · rw [eq]
    exact hi _ H.shortB.bevel.1

theorem Bond.clear (H : Bond s τ η U V a b w A B K L M)
    (hs : 0 < s) (sm : s ≤ 1/10000) (tr : 0 < τ) (bound : τ ≤ 1/4)
    (tiny : 0 < η) (te : η ≤ τ/100) : Clear s η U V a b w := by
  have ka : Split K B := ⟨H.shortA.sep.right,H.tiles.left,H.shortA.sep.inRight,
    H.tiles.inLeft,H.first⟩
  have lb : Split L A := ⟨H.shortB.sep.right,H.tiles.right,H.shortB.sep.inRight,
    H.tiles.inRight,H.second⟩
  have ma : Split M B := ⟨H.extra.sep.right,H.tiles.left,H.extra.sep.inRight,
    H.tiles.inLeft,H.third⟩
  refine ⟨H.shortA.aperture hs sm tr tiny te,H.shortB.aperture hs sm tr tiny te,
    H.extra.aperture hs sm tr tiny te,?_,?_,?_,?_⟩
  · intro t pos size h
    exact ka.excludes (radius H.tiles.left H.pivotB H.longB (by norm_num) pos size.le)
      (H.shortA.inside hs h)
  · intro t pos size h
    exact lb.excludes (radius H.tiles.right H.pivotA H.longA (by linarith) pos size.le)
      (H.shortB.inside hs h)
  · rintro z ⟨h,k⟩
    exact Set.disjoint_left.mp H.pair (H.shortA.inside hs h) (H.shortB.inside hs k)
  · intro h
    exact ma.excludes H.longB (H.extra.inside hs h)

theorem Bond.locked (H : Bond s τ η U V a b w A B K L M)
    (hs : 0 < s) (sm : s ≤ 1/10000) (tr : 0 < τ) (bound : τ ≤ 1/4)
    (tiny : 0 < η) (te : η ≤ τ/100) (small : η ≤ s) :
    U = -E ∧ V = -N := by
  obtain ⟨n,sep⟩ := H.support bound
  have axes := H.shortB.axes
  exact Lock.locked hs sm (by linarith) tiny small axes.first axes.second axes.perp sep
    (H.clear hs sm tr bound tiny te)

end VertexDecision.Lock

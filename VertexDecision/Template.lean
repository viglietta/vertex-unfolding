import VertexDecision.Placement

noncomputable section
namespace VertexDecision.Lock
open Flare
open VertexDecision.Slide (Split Axes)

variable {A B K L M S : Set V2} {a b u v p : V2} {s c h : ℝ}

def tau (s : ℝ) := s^2/400
def eta (s : ℝ) := s^4/400000
def slope (s : ℝ) := (31920+157601*s)/(157601-31920*s)

inductive End
  | ordinary (nextLong : Bool)
  | station

def short (s : ℝ) : V2 := (1,s)
def long (s : ℝ) : V2 := (-5/4,5*s/4+eta s)
def shortBack (s : ℝ) : V2 := (1-tau s,(1-tau s)*s-eta s)
def longBack (s : ℝ) : V2 := (-5/4+tau s,(5/4-tau s)*s)
def untagged (s : ℝ) : V2 := (-5/4,5*s/4)

def rightEnd (s : ℝ) : End → V2
  | .ordinary k => (5/2-5*s/4-(if k then eta s else 0),5/4)
  | .station => (7/4,s+3*slope s/4)

def leftEnd (s : ℝ) : End → V2
  | .ordinary _ => (-5/2+s,3/2)
  | .station => (-7/4,5*s/4+slope s/2)

def reference (s : ℝ) (i : End) (own : Bool) : Set V2 :=
  {0,shortBack s,short s,rightEnd s i} ∪
    (if own then {long s,longBack s,leftEnd s i} else {untagged s})

variable {i j : End}

private theorem params (pos : 0 < s) (sm : s ≤ 1/10000) :
    0 < tau s ∧ tau s ≤ 1/4 ∧ 0 < eta s ∧ eta s ≤ tau s/100 ∧ eta s ≤ s ∧
      1/5 < slope s ∧ slope s < 21/100 := by
  have den : 0 < 157601-31920*s := by linarith
  have k : s^2 ≤ s := by nlinarith
  have m : s^4 ≤ s^2 := by nlinarith [sq_nonneg s]
  unfold tau eta slope
  rw [lt_div_iff₀ den,div_lt_iff₀ den]
  exact ⟨by positivity,by linarith,by positivity,by linarith [sq_nonneg s],by linarith,
    by linarith,by linarith⟩

private theorem rich (f : V2 → V2) (o : 0 ∈ S) (l : a ∈ S) (r : b ∈ S)
    (d : det a b ≠ 0)
    (rigid : ∀ x ∈ S, ∀ y ∈ S, c*sq2 (f x-f y) = sq2 (x-y))
    (img : f '' S ⊆ A) : (interior (convexHull ℝ A)).Nonempty := by
  let x := f a-f 0
  let y := f b-f 0
  have u : c*sq2 x = sq2 a := by simpa [x] using rigid _ l _ o
  have v : c*sq2 y = sq2 b := by simpa [y] using rigid _ r _ o
  have w : c*sq2 (x-y) = sq2 (a-b) := by
    simpa [x,y] using rigid _ l _ r
  have e : c*dot2 x y = dot2 a b := by
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at u v w ⊢
    linear_combination (u+v-w)/2
  have neq : Plane.det x y ≠ 0 := by
    have eq : (det a b)^2 = c^2 * (Plane.det x y)^2 := by
      calc
        _ = sq2 a * sq2 b - (dot2 a b)^2 := by unfold det sq2 dot2; ring
        _ = _ := by rw [←u,←v,←e]; unfold sq2 dot2 Plane.det; ring
    intro k
    rw [k,zero_pow (by decide : 2 ≠ 0),mul_zero] at eq
    exact (pow_ne_zero 2 d) eq
  have incl (z : V2) (hz : z ∈ S) : f z ∈ convexHull ℝ A :=
    subset_convexHull ℝ A (img ⟨z,hz,rfl⟩)
  exact ⟨_,OpenTriangle.mem_interior (convex_convexHull ℝ A)
    (incl _ o) (incl _ l) (incl _ r) neq ⟨1/3,1/3,by norm_num,by norm_num,by norm_num,rfl⟩⟩

theorem TagCopy.interior (H : TagCopy s h p K) (pos : 0 < s) :
    (interior (convexHull ℝ K)).Nonempty := by
  obtain ⟨g,_,incl,d⟩ := H
  apply rich (a := (2*s,2*s/3)) (b := (2*s,-(2*s/3))) g _ _ _ _ d incl
  · simp [tagNine]
  · simp [tagNine]
  · simp [tagNine]
  · apply ne_of_lt
    simp only [det]
    nlinarith [sq_pos_of_pos pos]

private theorem richTile {own : Bool} {f : V2 → V2} (pos : 0 < s)
    (rigid : Rigid (reference s i own) f)
    (img : f '' reference s i own ⊆ A) : (interior (convexHull ℝ A)).Nonempty := by
  have o : 0 ∈ reference s i own := by simp [reference]
  have l : short s ∈ reference s i own := by simp [reference]
  have r : shortBack s ∈ reference s i own := by simp [reference]
  refine rich (c := 1) f o l r ?_ (by simpa [Rigid] using rigid) img
  have e : det (short s) (shortBack s) = -eta s := by simp [det,short,shortBack]; ring
  rw [e]
  exact neg_ne_zero.mpr (by unfold eta; positivity)

theorem TagCopy.hull (H : TagCopy s h p K) : TagCopy s h p (convexHull ℝ K) := by
  obtain ⟨g,o,i,d⟩ := H
  exact ⟨g,o,i.trans (subset_convexHull ℝ K),d⟩

private theorem short_bevel (pos : 0 < s) (sm : s ≤ 1/10000)
    (inner : place u v (shortBack s) ∈ A) (outer : place u v (rightEnd s i) ∈ A) :
    Bevel A (axis s u v) u v s (tau s) (eta s) := by
  obtain ⟨_,_,h,t,e,m,n⟩ := params pos sm
  refine ⟨?_,(rightEnd s i).1-1,(rightEnd s i).2-s,?_,?_,?_,?_⟩
  · convert inner using 1
    apply Prod.ext <;> simp [place,shortBack,axis] <;> ring
  · cases i with
    | station => norm_num [rightEnd]
    | ordinary k => cases k <;> simp [rightEnd] <;> linarith
  · cases i with
    | station => simp [rightEnd]; linarith
    | ordinary k => cases k <;> simp [rightEnd] <;> linarith
  · cases i with
    | station => simp [rightEnd]; linarith
    | ordinary k => cases k <;> simp [rightEnd] <;> linarith
  · convert outer using 1
    apply Prod.ext <;> simp [axis,place] <;> ring

private theorem long_bevel (pos : 0 < s) (sm : s ≤ 1/10000)
    (inner : longBack s ∈ A) (outer : leftEnd s i ∈ A) :
    Bevel A ((5/4:ℝ) • axis s (-E) N + eta s • N) (-E) N s (tau s) (eta s) := by
  obtain ⟨_,_,h,t,e,m,n⟩ := params pos sm
  refine ⟨?_, -(leftEnd s i).1-5/4,(leftEnd s i).2-5*s/4-eta s,?_,?_,?_,?_⟩
  · convert inner using 1
    apply Prod.ext <;> simp [longBack,axis,E,N] <;> ring
  · cases i <;> norm_num [leftEnd]; linarith
  · cases i <;> simp [leftEnd] <;> linarith
  · cases i <;> simp [leftEnd] <;> linarith
  · convert outer using 1
    apply Prod.ext <;> simp [axis,E,N]; ring


private theorem short_attach (pos : 0 < s) (sm : s ≤ 1/10000)
    (axes : Axes u v)
    (sep : Split A K) (copy : TagCopy s h (place u v (short s)) K)
    (inner : place u v (shortBack s) ∈ A) (outer : place u v (rightEnd s i) ∈ A)
    (center : place u v (short s) ∈ A) :
    ∃ a, Attachment A K (axis s u v) u v a s (tau s) (eta s) := by
  have eq : place u v (short s) = axis s u v := by simp [short,place,axis]
  rw [eq] at copy center
  obtain ⟨a,unit,pts⟩ := copy.orientation axes pos
  exact ⟨a,sep,axes,center,short_bevel pos sm inner outer,unit,pts⟩

theorem rigid_seam {g : V2 → V2} (pos : 0 < s) (sm : s ≤ 1/10000)
    (ha : reference s i true ⊆ A)
    (sub : reference s j false ⊆ S) (hb : g '' S ⊆ B)
    (rigid : Rigid S g) (pivot : g 0 = 0)
    (hk : TagCopy s h (short s) K) (hl : TagCopy s h (g (short s)) L)
    (hm : TagCopy s h (long s) M)
    (ba : Apart B A) (ak : Apart A K) (bl : Apart B L) (am : Apart A M)
    (kb : Apart K B) (la : Apart L A) (mb : Apart M B) (kl : Apart K L) :
    ∀ x ∈ S, g x = -x := by
  have idrigid : Rigid (reference s i true) id := fun _ _ _ _ => rfl
  have na := richTile (A := A) pos idrigid (by simpa using ha)
  have nb := richTile pos (fun x hx y hy => rigid x (sub hx) y (sub hy))
    ((Set.image_mono sub).trans hb)
  have sp {C D : Set V2} (nc : (interior (convexHull ℝ C)).Nonempty)
      (nd : (interior (convexHull ℝ D)).Nonempty) (ap : Apart C D) :
      Split (convexHull ℝ C) (convexHull ℝ D) :=
    ⟨convex_convexHull _ _,convex_convexHull _ _,nc,nd,(separation_iff C D).mpr ap⟩
  have o : 0 ∈ reference s j false := by simp [reference]
  have l : short s ∈ reference s j false := by simp [reference]
  have r : shortBack s ∈ reference s j false := by simp [reference]
  have d : det (short s) (shortBack s) ≠ 0 := by
    have eq : det (short s) (shortBack s) = -eta s := by simp [det,short,shortBack]; ring
    rw [eq]
    exact neg_ne_zero.mpr (by unfold eta; positivity)
  obtain ⟨U,V,axes,f⟩ := orientation rigid (sub o) (sub l) (sub r) d
  simp only [pivot,zero_add] at f
  have ident (x : V2) : place E N x = x := by simp [place,E,N]
  have a (x : V2) (hx : x ∈ reference s i true) : x ∈ convexHull ℝ A :=
    subset_convexHull ℝ A (ha hx)
  have a' (x : V2) (hx : x ∈ reference s i true) : place E N x ∈ convexHull ℝ A := by
    rw [ident]
    exact a x hx
  have b (x : V2) (hx : x ∈ reference s j false) : place U V x ∈ convexHull ℝ B := by
    rw [←f _ (sub hx)]
    exact subset_convexHull ℝ B (hb ⟨x,sub hx,rfl⟩)
  have en : Axes E N := by constructor <;> norm_num [E,N,sq2,dot2]
  have en' : Axes (-E) N := by constructor <;> norm_num [E,N,sq2,dot2]
  obtain ⟨p,ht⟩ := short_attach (i := i) pos sm en (sp na (hk.interior pos) ak)
    (by rw [ident]; exact hk.hull) (a' _ (by simp [reference])) (a' _ (by simp [reference]))
    (a' _ (by simp [reference]))
  rw [f _ (sub l)] at hl
  obtain ⟨q,it⟩ := short_attach (i := j) pos sm axes (sp nb (hl.interior pos) bl)
    hl.hull (b _ r) (b _ (by simp [reference])) (b _ l)
  have longEq : (5/4:ℝ) • axis s (-E) N + eta s • N = long s := by
    apply Prod.ext <;> simp [long,axis,E,N] <;> ring
  obtain ⟨w,unit,pts⟩ := hm.hull.orientation en' pos
  have hbond : Bond s (tau s) (eta s) U V p q w (convexHull ℝ A) (convexHull ℝ B)
      (convexHull ℝ K) (convexHull ℝ L) (convexHull ℝ M) := by
    refine ⟨sp nb na ba,a _ (by simp [reference]),?_,?_,?_,ht,it,
      ⟨sp na (hm.interior pos) am,en',?_,long_bevel (i := i) pos sm
        (a _ (by simp [reference])) (a _ (by simp [reference])),unit,?_⟩,
      (separation_iff _ _).mpr kb,(separation_iff _ _).mpr la,
      (separation_iff _ _).mpr mb,(separation_iff _ _).mpr kl⟩
    · simpa only [place,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero] using b _ o
    · convert a (longBack s) (by simp [reference]) using 1
      apply Prod.ext <;> simp [longBack,axis,E,N]; ring
    · convert b (untagged s) (by simp [reference]) using 1
      apply Prod.ext <;> simp [untagged,place,axis] <;> ring
    · rw [longEq]
      exact a _ (by simp [reference])
    · rw [longEq]
      exact pts
  obtain ⟨t,tiny,e,em,es,_,_⟩ := params pos sm
  obtain ⟨pu,pv⟩ := hbond.locked pos sm t tiny e em es
  intro x hx
  rw [f _ hx,pu,pv]
  apply Prod.ext <;> simp [place,E,N]

end VertexDecision.Lock

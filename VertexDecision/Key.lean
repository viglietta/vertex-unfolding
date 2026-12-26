import VertexDecision.Profiles

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare
open VertexDecision.Slide (Near Split Branches Axes)

variable {p u v a b q : V2} {s : ℝ} {A B : Set V2}

theorem volume {x y z : V2} (h : x ∈ A) (i : y ∈ A) (j : z ∈ A)
    (k : Plane.det (y-x) (z-x) ≠ 0) : (interior (convexHull ℝ A)).Nonempty :=
  ⟨_,OpenTriangle.mem_interior (convex_convexHull ℝ A)
    (subset_convexHull ℝ _ h) (subset_convexHull ℝ _ i) (subset_convexHull ℝ _ j)
    k ⟨1/3,1/3,by norm_num,by norm_num,by norm_num,rfl⟩⟩

theorem split (h : Apart A B) (a : (interior (convexHull ℝ A)).Nonempty)
    (b : (interior (convexHull ℝ B)).Nonempty) : Split (convexHull ℝ A) (convexHull ℝ B) :=
  ⟨convex_convexHull _ _,convex_convexHull _ _,a,b,(separation_iff _ _).mpr h⟩

private theorem square_inside (c : Convex ℝ A)
    (i : p+a ∈ A) (j : p+b ∈ A) (k : p-a ∈ A) (l : p-b ∈ A)
    {t r : ℝ} (x : |t+r| ≤ 1) (y : |t-r| ≤ 1) : p+t • a+r • b ∈ A := by
  obtain ⟨xl,xh⟩ := abs_le.mp x
  obtain ⟨yl,yh⟩ := abs_le.mp y
  let X := fun u v : V2 => ((1+(t+r))/2) • u + ((1-(t+r))/2) • v
  let Y := fun u v : V2 => ((1+(t-r))/2) • u + ((1-(t-r))/2) • v
  have hx (u v : V2) (hu : u ∈ A) (hv : v ∈ A) : X u v ∈ A :=
    c hu hv (by linarith) (by linarith) (by ring)
  have hy (u v : V2) (hu : u ∈ A) (hv : v ∈ A) : Y u v ∈ A :=
    c hu hv (by linarith) (by linarith) (by ring)
  convert hy _ _ (hx _ _ i l) (hx _ _ j k) using 1
  apply Prod.ext <;> simp [X,Y] <;> ring

private theorem boxed {h : ℝ} (c : Convex ℝ A)
    (i : p+((2/5,-h) : V2) ∈ A) (j : p+((h,2/5) : V2) ∈ A)
    (k : p-((2/5,-h) : V2) ∈ A) (l : p-((h,2/5) : V2) ∈ A)
    (lo : 99/100 ≤ h) (hi : h ≤ 1) (small : Near (1/2) (q-p)) :
    q ∈ interior A := by
  let U := {z : V2 | |z.1-p.1| < 11/20 ∧ |z.2-p.2| < 11/20}
  have opened : IsOpen U := (isOpen_lt (f := fun z : V2 => |z.1-p.1|) (by fun_prop)
    continuous_const).inter (isOpen_lt (f := fun z : V2 => |z.2-p.2|) (by fun_prop) continuous_const)
  apply (interior_maximal (t := U) _ opened)
  · exact ⟨lt_of_le_of_lt small.1 (by norm_num),lt_of_le_of_lt small.2 (by norm_num)⟩
  intro z hz
  let x := z.1-p.1
  let y := z.2-p.2
  have hx : |x| ≤ 11/20 := (show |x| < 11/20 from hz.1).le
  have hy : |y| ≤ 11/20 := (show |y| < 11/20 from hz.2).le
  let d := 4/25+h^2
  have hd : 11/10 < d := by unfold d; nlinarith
  have pos : 0 < d := by linarith
  let t := (2/5*x-h*y)/d
  let r := (h*x+2/5*y)/d
  have bound {x : ℝ} (hx : |x| ≤ 11/20) :
      |(h+2/5)*x| ≤ 77/100 ∧ |(h-2/5)*x| ≤ 33/100 := by
    rw [abs_mul,abs_mul,abs_of_pos (by linarith : 0 < h+2/5),
      abs_of_pos (by linarith : 0 < h-2/5)]
    constructor <;> nlinarith [abs_nonneg x]
  obtain ⟨a,b⟩ := bound hx
  obtain ⟨c',e⟩ := bound hy
  have one : |t+r| ≤ 1 := by
    rw [show t+r = ((h+2/5)*x-(h-2/5)*y)/d by unfold t r; ring,abs_div,
      abs_of_pos pos,div_le_iff₀ pos]
    linarith [abs_sub ((h+2/5)*x) ((h-2/5)*y)]
  have two : |t-r| ≤ 1 := by
    rw [show t-r = -((h-2/5)*x+(h+2/5)*y)/d by unfold t r; ring,abs_div,
      abs_of_pos pos,div_le_iff₀ pos,abs_neg]
    linarith [abs_add_le ((h-2/5)*x) ((h+2/5)*y)]
  convert square_inside c i j k l one two using 1
  apply Prod.ext <;> simp [t,r,x,y] <;> field_simp <;> unfold d <;> ring

def keyMap (p u v : V2) (z : V2) := world p u v (2*z.1/5,2*z.2/5-1)

def tile (s : ℝ) (p u v : V2) (i j k l : Label) :=
  keyMap p u v '' corners (ordinary s i j k l)

def endTile (s : ℝ) (p u v : V2) := tile s p u v .single .plain .plain .plain

def offset (s : ℝ) (u v : V2) := (2/5:ℝ) • u - (1-2*s/5) • v

variable {i j k l : Label}

theorem tile_cross (s : ℝ) (p u v : V2) (i j k l : Label) :
    p+offset s u v ∈ tile s p u v i j k l ∧
    p+offset s v (-u) ∈ tile s p u v i j k l ∧
    p-offset s u v ∈ tile s p u v i j k l ∧
    p-offset s v (-u) ∈ tile s p u v i j k l := by
  have a (x y : Label) : short s ∈ piece s x y := by
    simp [piece,finish]
  have x : short s ∈ corners (ordinary s i j k l) := by simp [corners,ordinary,a]
  have y : turn (short s) ∈ corners (ordinary s i j k l) := by
    simp only [ordinary,corners,Set.mem_ofPred_eq,List.mem_append]
    exact .inl (.inl (.inr (List.mem_map.mpr ⟨_,a j k,rfl⟩)))
  have z : turn (turn (short s)) ∈ corners (ordinary s i j k l) := by
    simp only [ordinary,corners,Set.mem_ofPred_eq,List.mem_append]
    exact .inl (.inr (List.mem_map.mpr ⟨_,a k l,rfl⟩))
  have w : turn (turn (turn (short s))) ∈ corners (ordinary s i j k l) := by
    simp only [ordinary,corners,Set.mem_ofPred_eq,List.mem_append]
    exact .inr (List.mem_map.mpr ⟨_,a l i,rfl⟩)
  refine ⟨⟨_,x,?_⟩,⟨_,y,?_⟩,⟨_,z,?_⟩,⟨_,w,?_⟩⟩
  all_goals apply Prod.ext <;> simp [short,turn,offset,keyMap,world,place] <;> ring

theorem tile_center (s : ℝ) (p u v : V2) (i j k l : Label) :
    p ∈ convexHull ℝ (tile s p u v i j k l) := by
  obtain ⟨a,_,b,_⟩ := tile_cross s p u v i j k l
  convert (convex_convexHull ℝ _) (subset_convexHull ℝ _ a) (subset_convexHull ℝ _ b)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  apply Prod.ext <;> simp <;> ring

theorem gram_det (axes : Axes u v) : Plane.det u v ≠ 0 := by
  intro bad
  have e := Plane.gram u v
  rw [axes.first,axes.second,axes.perp,bad] at e
  norm_num at e

theorem tile_open (s : ℝ) (p : V2) (axes : Axes u v) (i j k l : Label) :
    (interior (convexHull ℝ (tile s p u v i j k l))).Nonempty := by
  obtain ⟨a,b,c,_⟩ := tile_cross s p u v i j k l
  apply volume a b c
  convert mul_ne_zero (show 2*(4/25+(1-2*s/5)^2) ≠ 0 by positivity) (gram_det axes) using 1
  simp [offset,Plane.det]
  ring

theorem tile_box (pos : 0 < s) (sm : s ≤ 1/10000) (near : Near (1/2) (q-p)) :
    q ∈ interior (convexHull ℝ (tile s p (-E) (-N) i j k l)) := by
  obtain ⟨a,b,c,d⟩ := tile_cross s p (-E) (-N) i j k l
  rw [show offset s (-E) (-N) = -((2/5,-(1-2*s/5)) : V2) by
    apply Prod.ext <;> simp [offset,E,N]] at a c
  rw [sub_neg_eq_add] at c
  rw [show offset s (-N) (- -E) = -((1-2*s/5,2/5) : V2) by
    apply Prod.ext <;> simp [offset,E,N]] at b d
  rw [sub_neg_eq_add] at d
  exact boxed (h := 1-2*s/5) (convex_convexHull _ _) (subset_convexHull ℝ _ c)
    (subset_convexHull ℝ _ d) (by rw [sub_eq_add_neg]; exact subset_convexHull ℝ _ a)
    (by rw [sub_eq_add_neg]; exact subset_convexHull ℝ _ b) (by linarith) (by linarith) near

def upperKey (s : ℝ) := endTile s (8,-s^2) (-E) (-N)

def lowerKey (s : ℝ) (p u v : V2) :=
  endTile s (p - (8:ℝ) • u + s^2 • v) u v

theorem keys (pos : 0 < s) (sm : s ≤ 1/10000) (axes : Axes u v)
    (apart : Apart (upperKey s) (lowerKey s p u v)) : Branches s p u v := by
  have a : ∀ z, Near (1/2) (z-((8,-s^2) : V2)) → z ∈ interior (convexHull ℝ (upperKey s)) :=
    fun _ h => tile_box pos sm h
  have i : (interior (convexHull ℝ (upperKey s))).Nonempty :=
    ⟨_,a (8,-s^2) (by norm_num [Near])⟩
  exact ⟨_,_,split apart i (tile_open s _ axes _ _ _ _),a,tile_center _ _ _ _ _ _ _ _⟩

end VertexDecision.Lock.Plate

import VertexDecision.MainTree
import VertexDecision.UniversalLatticeOffsets

noncomputable section
namespace VertexDecision.Universal.Trunk
open Flare Trace VertexDecision.Universal.Lattice
open scoped Classical

def middle (u : ℤ) (p : Pt) := grid u (along 2 p)
def post (u : ℤ) (p q : Pt) := middle u p + along (fortieths u 35) (q-p)
def transverse (p : Pt) : XY := (-p.2,p.1)
def frame (c a b : XY) := [c-a-b,c+a-b,c+a+b,c-a+b]
def core (u : ℤ) (p : Pt) := frame (middle u p) (fortieths u 8,0) (0,fortieths u 8)
def link (u : ℤ) (p q : Pt) :=
  post u p q :: post u q p :: frame (grid u (p+q)) (along (fortieths u 3) (q-p))
    (along (fortieths u 2) (transverse (q-p)))

def neighbors (p : Pt) : List Pt :=
  [(p.1,p.2-1),(p.1+1,p.2),(p.1,p.2+1),(p.1-1,p.2)]

def tips (u : ℤ) (p : Pt) (use : Pt → Prop) :=
  ((neighbors p).filter fun q => decide (use q)).map (post u p)

def tile (u : ℤ) (p : Pt) (use : Pt → Prop) :=
  let z := tips u p use
  if z.length = 4 then z else z ++ core u p

variable {p q : Pt} {use : Pt → Prop}

theorem near_iff : q ∈ neighbors p ↔ step p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨a,b⟩
  simp only [neighbors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
    step,abs_eq_max_neg]
  omega

theorem back (h : step p q) : step q p := by
  simpa only [step,abs_sub_comm] using h

theorem retained (u : ℤ) (h : step p q) (a : use q) : post u p q ∈ tile u p use := by
  have k : post u p q ∈ tips u p use :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨near_iff.mpr h,decide_eq_true a⟩)
  simp only [tile]
  split
  · exact k
  exact List.mem_append_left _ k

theorem arity (u : ℤ) (p : Pt) (use : Pt → Prop) : (tile u p use).length ≤ 7 := by
  have small : (tips u p use).length ≤ 4 := by
    rw [tips,List.length_map]
    exact List.length_filter_le _ _
  simp only [tile]
  split
  · omega
  rw [List.length_append,show (core u p).length = 4 by rfl]
  omega

theorem middle_ok (u : ℤ) (p : Pt) : At u (middle u p) (center p) := by
  rw [middle,At,(grid_ok _ _).real]
  simp [realPt,along,center]

theorem post_ok (u : ℤ) (p q : Pt) :
    At u (post u p q) (center p + (7/8:ℝ) • realPt (q-p)) := by
  have h : LR u (fortieths u 35) (7/8) := by
    convert fortieths_ok u 35 using 1
    norm_num
  exact (middle_ok u p).add (h.along _)

theorem offset (u : ℤ) (p q : Pt) :
    post u p q = grid u (p+q) - along (fortieths u 5) (q-p) := by
  ext <;> simp [post,middle,grid,along,fortieths,factor,Bar.scale] <;> ring

theorem ends (u : ℤ) (p q : Pt) :
    At u (post u p q) (realPt (p+q) - (1/8:ℝ) • realPt (q-p)) ∧
    At u (post u q p) (realPt (p+q) + (1/8:ℝ) • realPt (q-p)) := by
  have a := post_ok u p q
  have b := post_ok u q p
  constructor
  · convert a using 1
    ext <;> simp [center,realPt] <;> ring
  convert b using 1
  ext <;> simp [center,realPt] <;> ring

theorem axis (h : step p q) : sq2 (realPt (q-p)) = 1 := by
  have k := near_iff.mpr h
  simp only [neighbors,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl <;> norm_num [sq2,dot2,realPt]

end VertexDecision.Universal.Trunk

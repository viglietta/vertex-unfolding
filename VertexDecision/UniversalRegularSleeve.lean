import VertexDecision.UniversalRegularCore
import VertexDecision.UniversalFabricSlim
import VertexDecision.UniversalOpenReceiver

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

variable {δ : ℝ} {a b c e : Option Bool} {x y z : V2}

open Ten Branches
open Narrow (signX)
variable {L : ℝ} {j : Bool}

def mouth (δ : ℝ) (j : Bool) (z : V2) : V2 := (signX j (δ*z.1),-7/8+δ*z.2)

def pocket (L : ℝ) (j : Bool) (b c e : Mode) :=
  (mouth (1/(10*L)) j) ⁻¹' hull (1/(10*L)) (some j) b c e

theorem accepts (big : 40000 ≤ L) : Fabric.Slim (pocket L j b c e) L := by
  have p : 0 < L := by linarith
  have k {z} (h : mouth (1/(10*L)) j z ∈ part (1/(10*L)) (some j)) :
      z ∈ pocket L j b c e := subset_convexHull ℝ _ (mem.mpr (.inl h))
  constructor
  · apply k
    cases j
    · refine List.mem_cons.mpr (.inl ?_)
      ext <;> norm_num [mouth,signX,Narrow.side,Narrow.profile] <;> field_simp <;> ring
    simp only [part,List.mem_cons,List.not_mem_nil,or_false]
    right; right; right
    ext <;> norm_num [mouth,signX,Narrow.side,Narrow.profile,Fin.reduceSub] <;> field_simp <;> ring
  · apply k
    simp only [part,List.mem_cons,List.not_mem_nil,or_false]
    cases j
    · right; left
      ext <;> norm_num [mouth,signX,Narrow.side,Narrow.profile] <;> field_simp <;> ring
    right; right; left
    ext <;> norm_num [mouth,signX,Narrow.side,Narrow.profile,Fin.reduceSub] <;> field_simp <;> ring
  · apply k
    convert center _ (some j) using 1
    cases j <;> simp [mouth,signX,pin]
  · apply k
    simp only [part,List.mem_cons,List.not_mem_nil,or_false]
    cases j
    · right; right; right
      ext <;> norm_num [mouth,signX,Narrow.side,Narrow.profile] <;> field_simp <;> ring
    left
    ext <;> norm_num [mouth,signX,Narrow.side,Narrow.profile,Fin.reduceSub] <;> field_simp <;> ring
  change mouth (1/(10*L)) j (0,2*L) ∈ hull (1/(10*L)) (some j) b c e
  rw [show mouth (1/(10*L)) j (0,2*L) = (0,-7/8+1/5) by
    cases j <;> ext <;> simp [mouth,signX] <;> field_simp <;> ring]
  exact spine

end VertexDecision.Universal.Regular

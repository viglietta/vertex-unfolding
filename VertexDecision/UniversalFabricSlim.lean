import VertexDecision.UniversalReadBuild

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Cap Ten Ten.World Ten.Connector
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

open Branches
open Narrow (signX)

variable {S : Set V2} {L : ℝ}

structure Receiver (S : Set V2) (L : ℝ) : Prop where
  long : World.Test S false L (2*L) (17/20/L) (-9/20)
  reverse : World.Test S true L (2*L) (11/20/L) 0
  short : ∀ j, World.Test S j L L (11/20/L) 0

theorem Receiver.of_full {S : Set V2} {L : ℝ} (r : World.Receiver S L) (p : 0 < L)
    (cv : Convex ℝ S) : Receiver S L :=
  ⟨r.direct p cv,r.reverse p cv,r.shortFace p cv⟩

structure Slim (S : Set V2) (L : ℝ) : Prop where
  left : ((-9/4*L,117/80):V2) ∈ S
  knee : ((-3/2*L,33/40):V2) ∈ S
  zero : (0:V2) ∈ S
  right : ((9/4*L,99/80):V2) ∈ S
  high : ((0,2*L):V2) ∈ S

theorem Slim.tests (h : Slim S L) (p : 0 < L) (cv : Convex ℝ S) : Receiver S L := by
  constructor
  · constructor
    · have t := cv h.left h.knee (show (0:ℝ) ≤ 5/6 by norm_num)
        (show (0:ℝ) ≤ 1/6 by norm_num) (by norm_num)
      convert t using 1
      ext <;> simp [flank,World.mirror,signX] <;> field_simp <;> ring
    · have t := cv h.left h.knee (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      convert t using 1
      ext <;> simp [flank,World.mirror,signX] <;> field_simp <;> ring
    exact h.high
  · constructor
    · have t := cv h.right h.zero (show (0:ℝ) ≤ 17/18 by norm_num)
        (show (0:ℝ) ≤ 1/18 by norm_num) (by norm_num)
      convert t using 1
      ext <;> simp [flank,World.mirror,signX] <;> field_simp <;> ring
    · have t := cv h.right h.zero (show (0:ℝ) ≤ 5/6 by norm_num)
        (show (0:ℝ) ≤ 1/6 by norm_num) (by norm_num)
      convert t using 1
      ext <;> simp [flank,World.mirror,signX] <;> field_simp <;> ring
    exact h.high
  intro j
  have k : World.mirror j (-3/2*L,33/40) ∈ S := by
    cases j
    · exact h.knee
    have t := cv h.right h.zero (show (0:ℝ) ≤ 2/3 by norm_num)
      (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)
    convert t using 1
    ext <;> simp [World.mirror,signX] <;> ring
  constructor
  · have t := cv k h.zero (show (0:ℝ) ≤ 3/4 by norm_num)
      (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
    convert t using 1
    cases j <;> ext <;> simp [flank,World.mirror,signX] <;> field_simp <;> ring
  · have t := cv k h.zero (show (0:ℝ) ≤ 7/12 by norm_num)
      (show (0:ℝ) ≤ 5/12 by norm_num) (by norm_num)
    convert t using 1
    cases j <;> ext <;> simp [flank,World.mirror,signX] <;> field_simp <;> ring
  exact h.high

theorem slim_of_receiver (cv : Convex ℝ S) (h : World.Receiver S L) : Slim S L := by
  refine ⟨?_,h.knee,h.zero,?_,h.high⟩
  · have g := cv h.left h.knee (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    convert g using 1
    ext <;> simp <;> ring
  have g := cv h.right h.zero (show (0:ℝ) ≤ 3/4 by norm_num)
    (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  convert g using 1
  ext <;> simp <;> ring

def Slim.assemble {U K R : Type} {A : Pins U K R} {C : R → V2} {k : ℝ}
    {low top : Plate A C k} {m : ℕ} (big : 40000 ≤ L) (pos : 0 < k)
    (a : low.Bond top 0) (b : low.id ≠ top.id)
    (conn : ∀ i, plate L (long L) (short L) i ∈ low.face)
    (recv : Slim top.face L)
    (left : RowData low top m L false) (right : RowData low top m L true) :
    Joint low top m L := by
  have p : 0 < L := by linarith
  have cv : Convex ℝ top.face := convex_convexHull _ _
  have t := recv.tests p cv
  exact ⟨big,a,b,mouth big cv conn recv.zero t.short,left.panels,right.panels,
    (left.chain big pos).1,(right.chain big pos).1,left.same,right.same,left.remote,right.remote,
    (left.chain big pos).2,(right.chain big pos).2,t.long,t.reverse,t.short⟩

end VertexDecision.Universal.Fabric


import VertexDecision.UniversalReadPattern

noncomputable section
namespace VertexDecision.Ten.World
open Flare Cap Connector

variable {S : Set V2} {L : ℝ}

structure Receiver (S : Set V2) (L : ℝ) : Prop where
  left : ((-3*L,21/10) : V2) ∈ S
  knee : ((-3/2*L,33/40) : V2) ∈ S
  zero : (0 : V2) ∈ S
  right : ((3*L,33/20) : V2) ∈ S
  high : ((0,2*L) : V2) ∈ S

theorem Receiver.direct (h : Receiver S L) (p : 0 < L) (cv : Convex ℝ S) :
    Test S false L (2*L) (17/20/L) (-9/20) := by
  constructor
  · have a := cv h.left h.knee (show (0:ℝ) ≤ 5/12 by norm_num)
      (show (0:ℝ) ≤ 7/12 by norm_num) (by norm_num)
    convert a using 1
    ext <;> simp [flank,mirror,Narrow.signX] <;> field_simp <;> ring
  · have a := cv h.left h.knee (show (0:ℝ) ≤ 1/4 by norm_num)
      (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
    convert a using 1
    ext <;> simp [flank,mirror,Narrow.signX] <;> field_simp <;> ring
  exact h.high

theorem Receiver.reverse (h : Receiver S L) (p : 0 < L) (cv : Convex ℝ S) :
    Test S true L (2*L) (11/20/L) 0 := by
  constructor
  · have a := cv h.right h.zero (show (0:ℝ) ≤ 17/24 by norm_num)
      (show (0:ℝ) ≤ 7/24 by norm_num) (by norm_num)
    convert a using 1
    ext <;> simp [flank,mirror,Narrow.signX] <;> field_simp <;> ring
  · have a := cv h.right h.zero (show (0:ℝ) ≤ 5/8 by norm_num)
      (show (0:ℝ) ≤ 3/8 by norm_num) (by norm_num)
    convert a using 1
    ext <;> simp [flank,mirror,Narrow.signX] <;> field_simp <;> ring
  exact h.high

theorem Receiver.shortFace (h : Receiver S L) (p : 0 < L) (cv : Convex ℝ S)
    (j : Bool) : Test S j L L (11/20/L) 0 := by
  have b : (mirror j (-3/2*L,33/40)) ∈ S := by
    cases j
    · exact h.knee
    have a := cv h.right h.zero (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    convert a using 1
    ext <;> simp [mirror,Narrow.signX] <;> ring
  constructor
  · have a := cv b h.zero (show (0:ℝ) ≤ 3/4 by norm_num)
      (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
    convert a using 1
    cases j <;> ext <;> simp [flank,mirror,Narrow.signX] <;> field_simp <;> ring
  · have a := cv b h.zero (show (0:ℝ) ≤ 7/12 by norm_num)
      (show (0:ℝ) ≤ 5/12 by norm_num) (by norm_num)
    convert a using 1
    cases j <;> ext <;> simp [flank,mirror,Narrow.signX] <;> field_simp <;> ring
  exact h.high

variable {U K R : Type} {A : Pins U K R} {C g : R → V2} {k : ℝ}
  {low top : Plate A C k} {m : ℕ} {j : Bool}

structure RowData (low top : Plate A C k) (m : ℕ) (L : ℝ) (j : Bool) where
  panels : ℕ → Plate A C k
  labels : ∀ i n, i < n → n ≤ m+3 → (panels i).id ≠ (panels n).id
  pins : ∀ i, i ≤ m+2 → (panels i).Bond (panels (i+1)) (anchor (key L j) m i)
  lead : ∀ i, i ≤ m → ∀ n, Narrow.vertex (1/50) n ∈ (panels i).face
  pen : ∀ n, Shape.U (key L j) n ∈ (panels (m+1)).face
  tail : ∀ n, Shape.V (key L j) n ∈ (panels (m+2)).face
  connector : ∀ n, localize L (long L) (short L) j n ∈ (panels (m+3)).face
  same : Same low (panels (m+3)) j (if j then L else 2*L) (key L j)
  remote : top.id ≠ (panels (m+2)).id

theorem RowData.chain (d : RowData low top m L j) (big : 40000 ≤ L) (pos : 0 < k) :
    Chain d.panels m L (key L j) ∧ stop ∈ (d.panels (m+2)).face := by
  have l : Layout (fun i => (d.panels i).face) m L j :=
    ⟨big,fun _ _ => convex_convexHull _ _,d.lead,d.pen,d.tail,d.connector⟩
  exact ⟨⟨pos,l.pattern.1,d.labels,d.pins⟩,l.pattern.2⟩

def assemble (big : 40000 ≤ L) (pos : 0 < k)
    (a : low.Bond top 0) (b : low.id ≠ top.id)
    (conn : ∀ i, plate L (long L) (short L) i ∈ low.face)
    (recv : Receiver top.face L)
    (left : RowData low top m L false) (right : RowData low top m L true) :
    Joint low top m L := by
  have p : 0 < L := by linarith
  have cv : Convex ℝ top.face := convex_convexHull _ _
  have t := recv.shortFace p cv
  exact ⟨big,a,b,mouth big cv conn recv.zero t,left.panels,right.panels,
    (left.chain big pos).1,(right.chain big pos).1,left.same,right.same,left.remote,right.remote,
    (left.chain big pos).2,(right.chain big pos).2,recv.direct p cv,recv.reverse p cv,t⟩

end VertexDecision.Ten.World

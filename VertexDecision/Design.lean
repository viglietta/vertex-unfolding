import VertexDecision.Extraction

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}

structure Design (Q : Fin m → Equation (Fin n)) (s : ℝ) where
  tiny : Tiny s
  pts : Map
  layout : Layout Q pts (s^4)
  localSteps : Local pts (n+3*m) (s^4)

namespace Design
variable (D : Design Q s)

def F := bodies D.pts
def W := bodies (VertexDecision.Array.extra D.pts)
def pos (v : Node) : V2 := shift (body D.F D.W v)
def diff (z : Slot) := D.pos z.right - D.pos z.left
def atPin (z : Slot) (i : Fin 8) := focus z i + D.pos z.left

theorem offset (p : Port) : p.centerAt D.F D.W = focus p.slot p.num + D.pos p.owns := rfl

theorem start (z : Slot) (i : Fin 8) :
    (firstPort z i).centerAt D.F D.W = D.atPin z i := rfl

theorem finish (z : Slot) (i : Fin 8) :
    (firstPort z i).peer.centerAt D.F D.W = D.atPin z i + D.diff z := by
  change focus z i + D.pos z.right = _
  unfold atPin diff; abel

theorem delta (z : Slot) (i : Fin 8) : (firstPort z i).jump D.F D.W = D.diff z := by
  rw [Port.jump,D.finish,D.start,add_sub_cancel_left]

theorem pos_main (i j : ℕ) : D.pos (.main i j) = D.pts i j := by
  simp [pos,body,F,bodies,shift,VertexDecision.Array.trans]

theorem pos_aux (i j : ℕ) : D.pos (.aux i j) = VertexDecision.Array.extra D.pts i j := by
  simp [pos,body,W,bodies,shift,VertexDecision.Array.trans]

include D in
theorem scale : Scale s (s^4) := Scale.fourth D.tiny.1 D.tiny.sm

theorem board : Board Q D.F D.W s (s^4) := build_board D.scale D.layout D.localSteps

theorem sx (a : i < n+3*m) : |xx D.pts i| ≤ s^2/100 := (D.localSteps i a).1.trans D.scale.fit
theorem sy (a : i < n+3*m) : |yy D.pts i| ≤ s^2/100 := (D.localSteps i a).2.trans D.scale.fit

theorem across (a : i < n+3*m) (b : j ≤ n+3*m) :
    D.diff (.across i j) = (xx D.pts i,0) := by
  simp only [diff,Slot.left,Slot.right,pos_main]
  have h := relative (D.board.frame D.scale) a b
  simpa only [F,shifts_bodies] using h

theorem col (b : j < n+3*m) :
    D.diff (.rise 0 j) = (0,yy D.pts j) := by
  ext <;> simp [diff,Slot.left,Slot.right,pos_main,yy,D.layout.1.1 0 (Nat.zero_le _) j b]

theorem aux (a : i < n+3*m) (b : j < n+3*m) :
    D.diff (.rise (i+1) j) = (0,xx D.pts i) := by
  simp only [diff,Slot.left,Slot.right,pos_main,pos_aux]
  exact extra_step D.layout.1 a b.le

theorem diag (a : i < n+3*m) (b : j < n+3*m) :
    D.diff (.diagonal i j) = (xx D.pts i,yy D.pts j) := by
  simp only [diff,Slot.left,Slot.right,pos_main]
  exact D.layout.1.diff a b

theorem lower (a : i < n+3*m) (b : j < n+3*m) :
    D.diff (.lower i j) = (xx D.pts i,xx D.pts i) := by
  have d : D.diff (.lower i j) = D.diff (.across i j) + D.diff (.rise (i+1) j) := by
    simp only [diff,Slot.left,Slot.right]; abel
  rw [d,D.across a b.le,D.aux a b]
  simp

theorem link (a : i < n+3*m) (b : j < n+3*m) :
    D.diff (.link i j) = (0,yy D.pts j-xx D.pts i) := by
  have d : D.diff (.link i j) = D.diff (.diagonal i j)-D.diff (.lower i j) := by
    simp only [diff,Slot.left,Slot.right]; abel
  rw [d,D.diag a b,D.lower a b]
  simp

theorem upper (a : i+1 < n+3*m) (b : j < n+3*m) :
    D.diff (.upper i j) = (xx D.pts (i+1),yy D.pts j-xx D.pts i) := by
  have d : D.diff (.upper i j) = D.diff (.link i j) + D.diff (.across (i+1) (j+1)) := by
    simp only [diff,Slot.left,Slot.right]; abel
  rw [d,D.link (by omega) b,D.across a b]
  simp

theorem close (h : z.used (n+3*m)) : Near (1/1000) (D.diff z) := by
  have x (i : ℕ) (a : i < n+3*m) := abs_le.mp (D.layout.2.2.1 i a).1
  have y (i : ℕ) (a : i < n+3*m) := abs_le.mp (D.layout.2.2.1 i a).2
  cases z with
  | across i j => rw [D.across h.1 h.2]
                  simp only [Near,abs_le]
                  exact ⟨⟨by linarith [x i h.1],by linarith [x i h.1]⟩,by norm_num,by norm_num⟩
  | rise i j =>
    cases i with
    | zero =>
      rw [D.col h.2]
      simp only [Near,abs_le]
      exact ⟨⟨by norm_num,by norm_num⟩,by linarith [y j h.2],by linarith [y j h.2]⟩
    | succ i =>
      rw [D.aux h.1 h.2]
      simp only [Near,abs_le]
      exact ⟨⟨by norm_num,by norm_num⟩,by linarith [x i h.1],by linarith [x i h.1]⟩
  | upper i j =>
    rw [D.upper h.1 h.2]
    have a := x (i+1) h.1
    have b := x i (Nat.lt_of_succ_lt h.1)
    have c := y j h.2
    simp only [Near,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  | lower i j =>
    rw [D.lower h.1 h.2]
    have a := x i h.1
    exact ⟨(D.layout.2.2.1 i h.1).1.trans (by norm_num),(D.layout.2.2.1 i h.1).1.trans (by norm_num)⟩
  | diagonal i j =>
    rw [D.diag h.1 h.2]
    exact ⟨(D.layout.2.2.1 i h.1).1.trans (by norm_num),(D.layout.2.2.1 j h.2).2.trans (by norm_num)⟩
  | link i j =>
    rw [D.link h.1 h.2]
    have a := x i h.1
    have b := y j h.2
    simp only [Near,abs_le]
    exact ⟨⟨by norm_num,by norm_num⟩,by linarith,by linarith⟩

theorem pinBay (h : z.used (n+3*m)) (c : code Q z 3 = some .hinge) :
    Near (s^2/100) (D.diff z) ∧ dot2 (transverse z) (D.diff z) = 0 := by
  obtain ⟨e,rfl⟩ := hPair h c
  rcases e with (j|⟨i,j⟩)|⟨i,j⟩
  · rw [pin,D.col j.isLt]
    exact ⟨⟨by simp; positivity,D.sy j.isLt⟩,by simp [transverse,Slot.swap,dot2,Slide.E]⟩
  · rw [pin,D.across i.isLt (Nat.le_of_lt_succ j.isLt)]
    exact ⟨⟨D.sx i.isLt,by simp; positivity⟩,by simp [transverse,Slot.swap,dot2,Slide.N]⟩
  · rw [pin,D.aux i.isLt j.isLt]
    exact ⟨⟨by simp; positivity,D.sx i.isLt⟩,by simp [transverse,Slot.swap,dot2,Slide.E]⟩

end Design
end VertexDecision.Trace.Build

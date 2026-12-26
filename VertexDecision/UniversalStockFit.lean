import VertexDecision.UniversalStock

noncomputable section
namespace VertexDecision.Universal.Stock.Built
open Flare Tilt Ten Connector Branches
open VertexMachine.UniversalRun (receiver)
variable {m : ℕ} {L : ℚ} {a : ℕ → Turn}

def draw (L : ℚ) (m : ℕ) (a : ℕ → Turn) : Piece m → V2 → V2
  | .inl _ => id
  | .inr (j,i) => Opening.layout m L a false j i.val

def region (L : ℚ) (m : ℕ) (a : ℕ → Turn) (p : Piece m) :=
  convexHull ℝ (draw L m a p '' shown L m p)

abbrev Fit (L : ℚ) (m : ℕ) (a : ℕ → Turn) :=
  Opening.Strict m L a (fun _ => cloud (receiver L)) (fun _ => Opening.straight)

theorem fits (big : (40000:ℚ) ≤ L) (m : ℕ) : ∃ a, Fit L m a := by
  obtain ⟨a,δ,_,_,d,h⟩ := Opening.four_rows m (show 40000 ≤ (L:ℝ) by exact_mod_cast big)
    (show (0:ℝ) < 1 by norm_num)
  exact ⟨a,h _ _ (fun _ => roof big) (fun _ => by
    norm_num [Retreat.near,Opening.straight]; exact d)⟩

theorem iso (p : Piece m) (x y : V2) :
    sq2 (draw L m a p x - draw L m a p y) = sq2 (x-y) := by
  rcases p with b|⟨j,i⟩
  · rfl
  exact Opening.layout_rigid _ _ _ _ _ _ x y

theorem pin (s : Fit L m a) (e : Tie m) :
    draw L m a ((graph m).left e) (real2 (outgoing L m e)) =
    draw L m a ((graph m).right e) (real2 (incoming L m e)) := by
  rcases e with _|⟨j,i⟩
  · rfl
  change Opening.layout m L a false j i.val (real2 (attachment L j m i.val)) =
    draw L m a (node m j (i.val+1)) (real2 (incoming L m (some (j,i))))
  rw [pinned,s.anchors false j i.val (by omega),incoming,node]
  by_cases he : i.val + 1 = m+3
  · rw [he,dite_eq_right (by omega : ¬m+3 < m+3),ite_eq_left rfl]
    exact socket L m a j
  rw [dite_eq_left (by omega : i.val+1 < m+3),ite_eq_right he]
  simp [draw,real2,show ((0,0):V2) = 0 from rfl]

theorem fixed : region L m a (.inl false) = Opening.hub L := by
  simp [region,draw,body,Opening.hub]

theorem cover : region L m a (.inl true) =
    Opening.dock L false Opening.straight (cloud (receiver L)) := by
  have g : Opening.straight.act = id := by
    funext p; simp [Turn.act,Opening.straight]
  simp [region,draw,Opening.dock,Opening.side,g]
  rfl

theorem row (s : Fit L m a) (j : Bool) (i : Fin (m+3)) :
    region L m a (.inr (j,i)) = Opening.panel m L a false j i.val := by
  rw [region,shape,s.shape]; rfl

end VertexDecision.Universal.Stock.Built

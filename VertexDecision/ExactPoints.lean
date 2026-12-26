import VertexDecision.Lens
import VertexDecision.Cutouts

noncomputable section
namespace VertexDecision
open Flare Lock Lock.Plate

theorem numQ (n : ℕ) [n.AtLeastTwo] : ScalarQ (OfNat.ofNat n) := by
  rw [← Nat.cast_ofNat]
  exact ScalarQ.nat n

namespace rational2
variable {x y : V2} {r : ℝ}

theorem pair {a b : ℝ} (s : ScalarQ a) (t : ScalarQ b) : rational2 (a,b) := ⟨s,t⟩
theorem origin : rational2 0 := ⟨.zero,.zero⟩
theorem add (h : rational2 x) (k : rational2 y) : rational2 (x+y) := ⟨h.1.add k.1,h.2.add k.2⟩
theorem sub (h : rational2 x) (k : rational2 y) : rational2 (x-y) := ⟨h.1.sub k.1,h.2.sub k.2⟩
theorem smul (a : ScalarQ r) (h : rational2 x) : rational2 (r • x) := ⟨a.mul h.1,a.mul h.2⟩
theorem ortho (h : rational2 x) : rational2 (perp x) := ⟨h.2.neg,h.1⟩

theorem corner (h : rational2 x) : rational2 (turn x) :=
  ⟨((numQ 5).div .two).sub h.2,((numQ 5).div .two).add h.1⟩

end rational2

macro "scalar_closure" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact Flare.ScalarQ.zero
    | exact Flare.ScalarQ.one
    | apply numQ
    | apply Flare.ScalarQ.neg
    | apply Flare.ScalarQ.pow
    | apply Flare.ScalarQ.add
    | apply Flare.ScalarQ.sub
    | apply Flare.ScalarQ.div
    | apply Flare.ScalarQ.mul
    | exact rational2.origin
    | apply rational2.pair
    | apply rational2.ortho
    | apply rational2.add
    | apply rational2.sub
    | apply rational2.smul)

def rationalList (l : List V2) := ∀ x ∈ l, rational2 x

namespace rationalList
variable {x y : V2} {s t : ℝ} {i j : Bool} {xs ys : List V2}

@[simp] theorem nil : rationalList [] := by simp [rationalList]
@[simp] theorem cons : rationalList (x::xs) ↔ rational2 x ∧ rationalList xs := by
  simp [rationalList]
@[simp] theorem append : rationalList (xs++ys) ↔ rationalList xs ∧ rationalList ys := by
  simp [rationalList]
  grind

theorem rotate (h : rationalList xs) : rationalList (xs.map turn) := by
  intro z hz
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp hz
  exact (h p k).corner

theorem bendQ (a : ScalarQ s) (b : ScalarQ t) (p : rational2 x) (q : rational2 y) :
    rational2 (bend s x y t) := by
  unfold bend
  refine rational2.sub (rational2.add p (rational2.smul b (rational2.sub q p)))
    (rational2.smul ?_ (rational2.ortho (rational2.sub q p)))
  scalar_closure

theorem extra (a : ScalarQ s) (p : rational2 x) (q : rational2 y) (i : Bool) :
    rationalList (after s x y i) ∧ rationalList (before s x y i) := by
  cases i <;> simp [before,after]
  constructor <;> apply bendQ <;> scalar_closure

theorem rearQ (a : ScalarQ s) (l : Label) : rationalList (rear s l) := by
  cases l <;> simp only [rear,cons,nil,and_true,short,shortBack,long,longBack,untagged,tau,eta]
  all_goals repeat' apply And.intro
  all_goals scalar_closure

theorem startQ (a : ScalarQ s) (i : Bool) : rational2 (lead s i) := by
  cases i <;> simp [lead,long,untagged] <;> scalar_closure

theorem pieceQ (a : ScalarQ s) (l r : Label) : rationalList (piece s l r) := by
  have t (i : Bool) := extra a (show rational2 (short s) by unfold short; scalar_closure)
    (startQ a r.owns).corner i
  rw [piece,append,append]
  exact ⟨⟨rearQ a l,(t _).1⟩,(t _).2⟩

theorem ordinaryQ (a : ScalarQ s) (i j k l : Label) : rationalList (ordinary s i j k l) := by
  simp only [ordinary,append,← List.map_map]
  exact ⟨⟨⟨pieceQ a i j,(pieceQ a j k).rotate⟩,(pieceQ a k l).rotate.rotate⟩,
    (pieceQ a l i).rotate.rotate.rotate⟩

end rationalList
end VertexDecision

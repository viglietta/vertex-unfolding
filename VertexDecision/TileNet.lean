import VertexDecision.Routes
import VertexDecision.SquareTile

noncomputable section
namespace VertexDecision.Trace
open Flare Lock.Plate
open scoped Classical

variable {S : Set Pt} {p q : Pt} {x y : V2} {s : ℝ}

def center (p : Pt) : V2 := (2*p.1,2*p.2)

theorem distant (h : p ≠ q) :
    (center p).1+2 ≤ (center q).1 ∨ (center q).1+2 ≤ (center p).1 ∨
    (center p).2+2 ≤ (center q).2 ∨ (center q).2+2 ≤ (center p).2 := by
  have g : p.1+1 ≤ q.1 ∨ q.1+1 ≤ p.1 ∨ p.2+1 ≤ q.2 ∨ q.2+1 ≤ p.2 := by
    by_contra e
    exact h (Prod.ext (by omega) (by omega))
  simp only [center]
  rcases g with u|u|u|u
  · left; linarith [(show (p.1:ℝ)+1 ≤ q.1 by exact_mod_cast u)]
  · right; left; linarith [(show (q.1:ℝ)+1 ≤ p.1 by exact_mod_cast u)]
  · right; right; left; linarith [(show (p.2:ℝ)+1 ≤ q.2 by exact_mod_cast u)]
  · right; right; right; linarith [(show (q.2:ℝ)+1 ≤ p.2 by exact_mod_cast u)]

theorem boxes {A B : Set V2} (a : ∀ z ∈ A, Slide.Near 1 (z-x))
    (b : ∀ z ∈ B, Slide.Near 1 (z-y))
    (h : x.1+2 ≤ y.1 ∨ y.1+2 ≤ x.1 ∨ x.2+2 ≤ y.2 ∨ y.2+2 ≤ x.2) :
    Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B)) := by
  simp only [Slide.Near,abs_le,Prod.fst_sub,Prod.snd_sub] at a b
  apply (separation_iff A B).mpr
  refine .inr (.inr ?_)
  rcases h with k|k|k|k
  · refine ⟨(1,0),x.1+1,by simp,?_,?_⟩
    · intro z hz; simp [dot2]; linarith [a z hz]
    · intro z hz; simp [dot2]; linarith [b z hz]
  · refine ⟨(-1,0),-x.1+1,by simp,?_,?_⟩
    · intro z hz; simp [dot2]; linarith [a z hz]
    · intro z hz; simp [dot2]; linarith [b z hz]
  · refine ⟨(0,1),x.2+1,by simp,?_,?_⟩
    · intro z hz; simp [dot2]; linarith [a z hz]
    · intro z hz; simp [dot2]; linarith [b z hz]
  · refine ⟨(0,-1),-x.2+1,by simp,?_,?_⟩
    · intro z hz; simp [dot2]; linarith [a z hz]
    · intro z hz; simp [dot2]; linarith [b z hz]

structure Network (S : Set Pt) where
  ok : ∀ p ∈ S, mask p.1 p.2
  bond : Pt → Pt → Prop
  at_site : ∀ p q, bond p q → p ∈ S ∧ q ∈ S ∧ step p q
  symm : ∀ p q, bond p q → bond q p

namespace Network

variable (A : Network S)

def mark (p q : Pt) : Label := marking (decide (even p)) (decide (A.bond p q))

theorem ready (p q : Pt) : (A.mark p q).bond = true ↔ A.bond p q := by
  simp [mark,marking,Label.bond]
  split_ifs <;> simp_all

theorem mid (p q : Pt) : AllowedMid (A.mark p q) ↔ A.bond p q := by
  rw [AllowedMid,A.ready]
  have t : (A.mark p q).tip = false := by
    unfold mark marking
    split_ifs <;> rfl
  simp [t]

theorem owner (e : A.bond p q) : (A.mark p q).owns = true ↔ (A.mark q p).owns = false := by
  have h := opposite (A.at_site _ _ e).2.2
  by_cases g : even q <;> simp [mark,marking,e,A.symm p q e,Label.owns,g,h]

def south (p : Pt) := A.mark p (p.1,p.2-1)
def east (p : Pt) := A.mark p (p.1+1,p.2)
def north (p : Pt) := A.mark p (p.1,p.2+1)
def west (p : Pt) := A.mark p (p.1-1,p.2)

theorem allowed (a : p ∈ S) : Allowed (A.south p) (A.east p) (A.north p) (A.west p) := by
  apply labels (A.ok p a)
  all_goals
    intro h
    exact A.ok _ (A.at_site _ _ (of_decide_eq_true h)).2.1

def shape (s : ℝ) (p : Pt) := tile s (center p) Slide.E Slide.N (A.south p) (A.east p)
  (A.north p) (A.west p)

theorem length (a : p ∈ S) (s : ℝ) :
    (ordinary s (A.south p) (A.east p) (A.north p) (A.west p)).length ≤ 18 :=
  ordinary_bound s (A.allowed a)

theorem no_overlap (pos : 0 < s) (sm : s ≤ 1/10000) (diff : p ≠ q) :
    Disjoint (interior (convexHull ℝ (A.shape s p))) (interior (convexHull ℝ (A.shape s q))) :=
  boxes (fun _ h => (tile_square pos sm h).near) (fun _ h => (tile_square pos sm h).near)
    (distant diff)

end Network
end VertexDecision.Trace

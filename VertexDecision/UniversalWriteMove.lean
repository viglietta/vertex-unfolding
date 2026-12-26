import VertexDecision.UniversalWriteMotion
import VertexDecision.TreeHingeMotion

noncomputable section
namespace VertexDecision.UniversalWrite
open Flare Branches Retreat Filter _root_.Topology StrictTree Variants ContactOptions

namespace Stage
variable {t : ℝ} {P : Turn → Prop} {s r : Stage} {x : V2}

theorem Works.rigid (h : Works t P s) (x y : V2) :
    sq2 (s.pose t x - s.pose t y) = sq2 (x-y) := by
  cases s with
  | fixed => rfl
  | first A =>
    obtain ⟨a,b,_,_,f,_⟩ := h
    simp only [pose,move,f,add_sub_add_left_eq_sub]
    exact a.rigid A.base x y
  | second A =>
    obtain ⟨a,b,_,_,_,f,_⟩ := h
    simp only [pose,move,f,add_sub_add_left_eq_sub]
    exact b.rigid A.mid x y
  | last A => simp [pose,move]

theorem Works.det (h : Works t P s) (x y z : V2) :
    Plane.det (s.pose t y - s.pose t x) (s.pose t z - s.pose t x) =
      Plane.det (y-x) (z-x) := by
  cases s with
  | fixed => rfl
  | first A =>
    obtain ⟨a,b,_,_,f,_⟩ := h
    simp only [pose,move,f,add_sub_add_left_eq_sub]
    exact a.oriented A.base x y z
  | second A =>
    obtain ⟨a,b,_,_,_,f,_⟩ := h
    simp only [pose,move,f,add_sub_add_left_eq_sub]
    exact b.oriented A.mid x y z
  | last A => simp [pose,move]

inductive Joint : Stage → Stage → V2 → Prop
  | same (s : Stage) (x : V2) : Joint s s x
  | start (A : Arm) : Joint (first A) fixed A.base
  | elbow (A : Arm) : Joint (second A) (first A) A.mid
  | finish (A : Arm) : Joint (last A) (second A) A.tip
  | reverse {s r : Stage} {x : V2} : Joint s r x → Joint r s x

theorem Joint.saved (j : Joint s r x) (hs : Works t P s) (hr : Works t P r) :
    s.pose t x = r.pose t x := by
  induction j with
  | same => rfl
  | start A => simp [pose,move,spin]
  | elbow A =>
    obtain ⟨a,b,h,_,f,g,_⟩ := hs
    simp only [pose,move,g,f,sub_self,Arm.mid,add_sub_cancel_left,h]
    simp [Turn.act]
  | finish A =>
    obtain ⟨a,b,_,h,_,g,_⟩ := hr
    simp only [pose,move,g,Arm.tip,add_sub_cancel_left,h]
    rw [Arm.back,Arm.reach,Arm.mid]
    abel
  | reverse _ ih => exact (ih hr hs).symm

inductive Speed : Stage → V2 → Prop
  | fixed : Speed Stage.fixed 0
  | endplate (A : Arm) : Speed (last A) A.vel

theorem Speed.motion {v : V2} (h : Speed s v) (t : ℝ) (x : V2) :
    s.pose t x = x + t • v := by
  cases h with
  | fixed => simp [pose,move]
  | endplate => rfl

end Stage

variable {F V : Type} {T : StrictTree.Tree F} {p : V → V3} {u : F → V → Prop}
    {z : F → V → V2} {v : F → V} {d : Frame F V}

def adjust (s : F → Stage) (z : F → V → V2) (t : ℝ) (i : F) (x : V) :=
  (s i).pose t (z i x)

theorem adjust_zero (s : F → Stage) (z : F → V → V2) : adjust s z 0 = z :=
  funext fun i => funext fun x => (s i).start (z i x)

theorem adjust_cont (s : F → Stage) (z : F → V → V2) (i : F) (x : V) :
    ContinuousAt (fun t => adjust s z t i x) 0 := (s i).cont _

theorem all_work [Finite F] (s : F → Stage) (m : ℕ) {L ε : ℝ}
    (big : 40000 ≤ L) (pos : 0 < ε) :
    ∃ a : ℕ → Turn, (∀ i, Narrow.Small (a i) ∧ 0 < (a i).s ∧ (a i).s < ε) ∧
      Ten.StrictSeries a m (Ten.Connector.long L) ∧ Ten.StrictSeries a m (Ten.Connector.short L) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ i, Stage.Works t
        (fun k => near ε k ∧ Ten.acceptsTurn L (a (m+2)) k) (s i) := by
  obtain ⟨a,δ,q,h,g,b,f⟩ := Ten.opening m big pos
  refine ⟨a,h,g,b,eventually_all.mpr fun i => ?_⟩
  filter_upwards [(s i).works_near (lt_min pos q)] with t w
  exact w.weaken fun k l =>
    ⟨⟨l.1,lt_of_lt_of_le l.2 (min_le_left _ _)⟩,
      f k l.1 (lt_of_lt_of_le l.2 (min_le_right _ _))⟩

def RetreatPair (u : F → V → Prop) (z : F → V → V2) (s : F → Stage) (i j : F) :=
  ∃ a b n : V2, ∃ r : ℝ, Stage.Speed (s i) a ∧ Stage.Speed (s j) b ∧
    dot2 n a < dot2 n b ∧ (∀ x, u i x → dot2 n (z i x) ≤ r) ∧
    (∀ x, u j x → r ≤ dot2 n (z j x))

theorem retreat_gap [Finite V] {s : F → Stage} {i j : F}
    (h : RetreatPair u z s i j) {t : ℝ} (pt : 0 < t) :
    Disjoint (shape u (adjust s z t) i) (shape u (adjust s z t) j) := by
  obtain ⟨a,b,n,r,f,g,less,lo,hi⟩ := h
  have eq (x y : V2) : dot2 n (x + t • y) = dot2 n x + t * dot2 n y := by
    simp [dot2]
    ring
  have step := mul_lt_mul_of_pos_left less pt
  apply (gap_iff ((Set.toFinite _).image _) ((Set.toFinite _).image _)).mp
  refine ⟨n,r+t*(dot2 n a + dot2 n b)/2,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    change dot2 n ((s i).pose t (z i x)) < _
    rw [f.motion,eq]
    linarith only [step,lo _ hx]
  rintro _ ⟨x,hx,rfl⟩
  change _ < dot2 n ((s j).pose t (z j x))
  rw [g.motion,eq]
  linarith only [step,hi _ hx]

end VertexDecision.UniversalWrite

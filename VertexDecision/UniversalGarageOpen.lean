import VertexDecision.UniversalGarageCore

noncomputable section
namespace VertexDecision.Universal.Garage
open Flare Trace.Build UniversalWrite
open Trace (Slot focus)
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read unit rate LeadsOf endpiece)
open Brace (Job)
open Bar (Node)
open SocketBlock (Piece)
open Wire (Sheet route)
open Distance (Box Bounded near_iff)
open Ten.Opening (Allowed)
open Ten.World (Pose)
open Branches (Turn)
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up b f k : Bool} {D : Design Q (rate u)} {j : Job Q} {L : ℚ}
    {large : 10^9 ≤ u} {big : 40000 ≤ L} {i r : Node} {x y c : V2}
    {A B : Set V2} {a : ℕ → Turn} {N w : ℕ} {δ : ℝ}

open Measure (Part addAt startAt liftAt piece rims common)
open Lock.Plate (hand)
variable {p q : Piece}

def Clear (s t : Stage) (A B : Set V2) :=
  Disjoint (convexHull ℝ A) (convexHull ℝ B) ∨
  ∃ v w, s.Speed v ∧ t.Speed w ∧ Spread A B v w

theorem Clear.swap {s t : Stage} (e : Clear s t A B) : Clear t s B A := by
  rcases e with v|⟨v,w,l,r,f⟩
  · exact .inl v.symm
  exact .inr ⟨w,v,r,l,f.swap⟩

def lifted (h : 0 < u) (L : ℚ) (D : Design Q (rate u)) (j : Job Q) (i r : Part) :=
  Clear (Drive.drive h D j (piece i)) (Drive.drive h D j (piece r)) (core D j L i) (core D j L r)

theorem lower_pin (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) :
    convexHull ℝ (core D j L (.face false true)) ∩ convexHull ℝ (core D j L .bar) =
      {startAt D j} := by
  have z := exact_core h large big D j (.face false true) .bar (by nofun) 1 zero_lt_one
  have s : (Drive.drive h D j (piece (.face false true))).pose 1 = id := rfl
  have t : (Drive.drive h D j (piece .bar)).pose 1 = id := rfl
  simp only [s,t,Set.image_id] at z
  ext x
  rw [z]
  simp [Measure.Meets,Measure.Pair,sub_eq_zero]

theorem upper_pin (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) :
    convexHull ℝ (core D j L .bar) ∩ convexHull ℝ (core D j L .top) =
      {startAt D j + liftAt D j} := by
  have z := exact_core h large big D j .bar .top (by nofun) 1 zero_lt_one
  have s : (Drive.drive h D j (piece .bar)).pose 1 = id := rfl
  have t : (Drive.drive h D j (piece .top)).pose 1 = id := rfl
  simp only [s,t,Set.image_id] at z
  ext x
  rw [z]
  simp [Measure.Meets,Measure.Pair,sub_eq_iff_eq_add',add_comm]

theorem open_low (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) :
    lifted h L D j .bar (.face false false) := by
  have g := (Measure.spec large D j).1
  refine .inr ⟨0,((1,0):V2),.fixed,.endplate (Drive.bend h D j false false),?_⟩
  rw [core_face h,hub_eq h,ite_eq_right Bool.false_ne_true,add_zero]
  apply Spread.offset
  refine ⟨(1,-1/20000000000),0,by norm_num [dot2],?_,?_⟩
  · intro y m
    have f := abs_le.mp (Measure.beam g m).1
    simp [dot2]
    linarith only [f]
  intro y m
  have f := (Jaw.limit (Device.range large big) false m).2.1
  simp [dot2,hand] at f ⊢
  linarith only [f]

theorem open_high (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (b : Bool) :
    lifted h L D j .bar (.face true b) := by
  have g := (Measure.spec large D j).1
  refine .inr ⟨0,((hand b,0):V2),.fixed,.endplate (Drive.bend h D j true b),?_⟩
  rw [core_face h,hub_eq h,ite_eq_left rfl]
  let n : V2 := (hand b,1/4)
  refine ⟨n,dot2 n (startAt D j + liftAt D j),by cases b <;> norm_num [dot2,n,hand],?_,?_⟩
  · rintro _ ⟨y,m,rfl⟩
    have f := abs_le.mp (Measure.beam g m).2
    cases b <;> simp [dot2,n,hand] <;> linarith only [f]
  rintro _ ⟨y,m,rfl⟩
  have f := (Measure.upper_edge (Device.range large big) m).1
  simp only [dot2,n,Prod.fst_add,Prod.snd_add,mul_add]
  linarith only [f]

theorem raise_cap (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (b : Bool) :
    lifted h L D j .top (.face true b) := by
  refine .inr ⟨0,((hand b,0):V2),.fixed,.endplate (Drive.bend h D j true b),?_⟩
  rw [core_face h,hub_eq h,ite_eq_left rfl]
  let n : V2 := (hand b,-3/2)
  refine ⟨n,dot2 n (startAt D j + liftAt D j),by cases b <;> norm_num [dot2,n,hand],?_,?_⟩
  · rintro _ ⟨_,⟨y,m,rfl⟩,rfl⟩
    have f := abs_le.mp (Measure.pendant_edge (Device.range large big) m).1
    cases b <;> simp [dot2,n,hand] <;> linarith only [f]
  rintro _ ⟨y,m,rfl⟩
  have f := (Measure.upper_edge (Device.range large big) m).2.1
  simp only [dot2,n,Prod.fst_add,Prod.snd_add,mul_add]
  linarith only [f]

end VertexDecision.Universal.Garage


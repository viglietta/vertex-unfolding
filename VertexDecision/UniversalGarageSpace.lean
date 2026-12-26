import VertexDecision.UniversalGarageJoin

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

structure Bounds (D : Design Q (rate u)) (j : Job Q) (p : Piece) (x : V2) : Prop where
  width : |x.1 - (center D j false).1| ≤ 8
  lo : (center D j false).2 - 87/8 ≤ x.2
  hi : x.2 ≤ (center D j true).2 + 87/8
  lower : p ≠ .rack false .stem → (center D j false).2 - 93/10 ≤ x.2
  upper : p ≠ .rack true .stem → x.2 ≤ (center D j true).2 + 93/10

structure Narrow (D : Design Q (rate u)) (j : Job Q) (x : V2) : Prop where
  width : ∀ up, |x.1 - (center D j up).1| ≤ 1
  lo : (center D j false).2 - 1 ≤ x.2
  hi : x.2 ≤ (center D j true).2 + 1

theorem Narrow.room (w : Narrow D j x) (p : Piece) : Bounds D j p x :=
  ⟨(w.width false).trans (by norm_num),by linarith only [w.lo],by linarith only [w.hi],
    fun _ => by linarith only [w.lo],fun _ => by linarith only [w.hi]⟩

theorem Narrow.excludes (w : Narrow D j x) (e : ¬front i)
    (z : Inside (frame up i) (center D j up) x) : False := by
  have r := abs_le.mp (w.width up)
  have v := ((zones up i).2.2.2).resolve_left e
  unfold Inside at z
  rcases v with q|q|q
  · have t : ((frame up i).r:ℝ) ≤ -20000000 := by exact_mod_cast q
    linarith only [z,t,r]
  · have t : (20000000:ℝ) ≤ (frame up i).l := by exact_mod_cast q
    linarith only [z,t,r]
  cases up
  · have t : ((frame false i).t:ℝ) ≤ -40000000 := by exact_mod_cast q
    linarith only [z,t,w.lo]
  have t : (40000000:ℝ) ≤ (frame true i).d := by exact_mod_cast q
  linarith only [z,t,w.hi]

theorem Rack.range (s : Rack h large big D j up i b A) (m : x ∈ convexHull ℝ A) :
    |x.1 - (center D j up).1| ≤ 7 ∧
    if up then (center D j up).2 - 3 ≤ x.2 ∧ x.2 ≤ (center D j up).2 + 87/8 ∧
        (i = .stem ∨ x.2 ≤ (center D j up).2 + 93/10)
    else (center D j up).2 - 87/8 ≤ x.2 ∧ x.2 ≤ (center D j up).2 + 3 ∧
        (i = .stem ∨ (center D j up).2 - 93/10 ≤ x.2) := by
  have z := s.inside m
  unfold Inside at z
  obtain ⟨l,r,q,_⟩ := zones up i
  constructor
  · have v : (-70000000:ℝ) ≤ (frame up i).l := by exact_mod_cast l
    have t : ((frame up i).r:ℝ) ≤ 70000000 := by exact_mod_cast r
    rw [abs_le]
    constructor <;> linarith only [z,v,t]
  cases up
  · change (-108750000:ℤ) ≤ (frame false i).d ∧ (frame false i).t ≤ 30000000 ∧
      (i = .stem ∨ -93000000 ≤ (frame false i).d) at q
    have v : (-108750000:ℝ) ≤ (frame false i).d := by exact_mod_cast q.1
    have t : ((frame false i).t:ℝ) ≤ 30000000 := by exact_mod_cast q.2.1
    rw [ite_eq_right Bool.false_ne_true]
    refine ⟨by linarith only [v,z],by linarith only [t,z],q.2.2.imp_right fun w => ?_⟩
    have e : (-93000000:ℝ) ≤ (frame false i).d := by exact_mod_cast w
    linarith only [e,z]
  change (-30000000:ℤ) ≤ (frame true i).d ∧ (frame true i).t ≤ 108750000 ∧
    (i = .stem ∨ (frame true i).t ≤ 93000000) at q
  have v : (-30000000:ℝ) ≤ (frame true i).d := by exact_mod_cast q.1
  have t : ((frame true i).t:ℝ) ≤ 108750000 := by exact_mod_cast q.2.1
  rw [ite_eq_left rfl]
  refine ⟨by linarith only [v,z],by linarith only [t,z],q.2.2.imp_right fun w => ?_⟩
  have e : ((frame true i).t:ℝ) ≤ 93000000 := by exact_mod_cast w
  linarith only [e,z]

theorem delta (h : 0 < u) (large : 10^9 ≤ u) (D : Design Q (rate u)) (j : Job Q) :
    |(center D j true).1 - (center D j false).1| ≤ 1 ∧
    (center D j false).2 + 99 ≤ (center D j true).2 := by
  have g := (Measure.spec large D j).1
  simp only [hub_eq h,ite_true,Bool.false_eq_true,ite_false,add_zero,Prod.fst_add,Prod.snd_add,
    add_sub_cancel_left]
  exact ⟨g.tiny.trans (by norm_num),add_le_add le_rfl g.lo⟩

theorem Rack.bounds (s : Rack h large big D j up i b A) (m : x ∈ convexHull ℝ A) :
    Bounds D j (.rack up i) x := by
  obtain ⟨t,g⟩ := delta h large D j
  obtain ⟨v,z⟩ := s.range m
  cases up
  · rw [ite_eq_right Bool.false_ne_true] at z
    exact ⟨v.trans (by norm_num),z.1,by linarith only [g,z.2.1],
      fun n => z.2.2.resolve_left (fun e => n (by rw [e])),fun _ => by linarith only [g,z.2.1]⟩
  rw [ite_eq_left rfl] at z
  exact ⟨by rw [abs_le]; constructor <;> linarith only [abs_le.mp v,abs_le.mp t],
    by linarith only [g,z.1],z.2.1,fun _ => by linarith only [g,z.1],
      fun n => z.2.2.resolve_left (fun e => n (by rw [e]))⟩

theorem Rack.opposite (s : Rack h large big D j up i b A)
    (t : Rack h large big D j (!up) r f B) : Disjoint (convexHull ℝ A) (convexHull ℝ B) := by
  apply Set.disjoint_left.mpr
  intro y l r
  have v := (s.range l).2
  have w := (t.range r).2
  have q := (delta h large D j).2
  cases up <;> simp only [Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false] at v w <;>
    linarith only [v.1,v.2.1,w.1,w.2.1,q]

end VertexDecision.Universal.Garage


import VertexDecision.UniversalGarageRack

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

theorem next_to (x : XY) (pair : Regular.paired (j.tile h up r) (j.tile h up i) x)
    (yes : Decor.short i = true) (no : Decor.short r = false)
    (s : Rack h large big D j up i b A) (t : Rack h large big D j up r f B) :
    convexHull ℝ A ∩ convexHull ℝ B =
    if b && f then {Drive.offset D j up + read u x} else ∅ := by
  have roof := shelter h large big j up no
  cases t with
  | spine d => exact (Bool.false_ne_true (no.symm.trans d)).elim
  | row d => exact (Bool.false_ne_true (no.symm.trans d)).elim
  | passive d =>
    cases s with
    | passive g => exact (Bool.false_ne_true (g.symm.trans yes)).elim
    | spine g =>
      rw [Bool.and_self,ite_eq_left rfl]
      exact StrictTree.move_inter (f:=(Drive.offset D j up + ·)) (by intro y z; simp)
        (roof.contact big pair yes)
    | row g ok len k l w e =>
      rw [Bool.false_and,ite_eq_right Bool.false_ne_true]
      have clear := roof.other (b:=k) (j:=l) pair yes ok (active_pin h j up yes) e
      exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr
        (fun x v w => Set.disjoint_left.mp clear (Measure.moved v) (Measure.moved w)))

theorem Rack.join (s : Rack h large big D j up i b A)
    (t : Rack h large big D j up (Bar.parent i) f B) (z : i ≠ .stem) :
    convexHull ℝ A ∩ convexHull ℝ B =
      if b && f then {Drive.mark D j up i} else ∅ := by
  have diff := Decor.bar_step i z
  cases p : Decor.short i
  · have q : Decor.short (Bar.parent i) = true := Bool.eq_true_of_not_eq_false (by rw [← p]; exact diff)
    rw [Set.inter_comm,Bool.and_comm]
    exact next_to _ (.inr (seam h j up z)) q p t s
  have q : Decor.short (Bar.parent i) = false := Bool.eq_false_iff.mpr (by rw [← p]; exact diff)
  exact next_to _ (.inl (seam h j up z)) p q s t

theorem Rack.free (s : Rack h large big D j up i b A)
    (t : Rack h large big D j up r f B) (ne : i ≠ r) (fin : ¬(front i ∧ front r))
    (apart : ¬adjacent i r) : Disjoint (convexHull ℝ A) (convexHull ℝ B) := by
  have v := (((grid up i r).resolve_left ne).resolve_left fin).resolve_left apart
  exact Set.disjoint_left.mpr (fun _ l k => separate v (s.inside l) (t.inside k))

theorem Rack.touch (s : Rack h large big D j up i b A)
    (t : Rack h large big D j up r f B) (ne : i ≠ r) (fin : ¬(front i ∧ front r)) :
    x ∈ convexHull ℝ A ∩ convexHull ℝ B ↔
      b = true ∧ f = true ∧
      ((i ≠ .stem ∧ Bar.parent i = r ∧ x = Drive.mark D j up i) ∨
       (r ≠ .stem ∧ Bar.parent r = i ∧ x = Drive.mark D j up r)) := by
  by_cases a : i ≠ .stem ∧ Bar.parent i = r
  · rcases a with ⟨v,rfl⟩
    have bad (u : Bar.parent i ≠ .stem) (w : Bar.parent (Bar.parent i) = i) : False := by
      have k := Bar.desc _ u
      rw [w] at k
      exact (Bar.desc i v).not_ge k.le
    rw [s.join t v]
    cases b <;> cases f <;> simp [v]; grind
  by_cases z : r ≠ .stem ∧ Bar.parent r = i
  · rcases z with ⟨v,rfl⟩
    rw [Set.inter_comm,t.join s v]
    cases b <;> cases f <;> simp [v]; grind
  rw [Set.disjoint_iff_inter_eq_empty.mp (s.free t ne fin (not_or.mpr ⟨a,z⟩))]
  simp only [Set.notMem_empty]
  tauto

end VertexDecision.Universal.Garage


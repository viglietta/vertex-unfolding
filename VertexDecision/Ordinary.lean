import VertexDecision.Bends

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s t : ℝ} {x y : V2} {a b c d : Label} {own : Bool}

theorem turn_bend (s : ℝ) (x y : V2) (t : ℝ) :
    turn (bend s x y t) = bend s (turn x) (turn y) t := by
  apply Prod.ext <;> simp [turn,bend,perp] <;> ring

theorem fourth (x : V2) : turn (turn (turn (turn x))) = x := by
  apply Prod.ext <;> simp [turn]

private theorem far_turn (h : AtRear x) :
    Far (turn x) ∧ Far (turn (turn x)) ∧ Far (turn (turn (turn x))) := by
  obtain ⟨l,r⟩ := abs_le.mp h.1
  obtain ⟨a,b⟩ := abs_le.mp h.2
  simp only [Far,Box,abs_le,turn]
  repeat' apply And.intro
  all_goals linarith

private theorem far_rear (pos : 0 < s) (sm : s ≤ 1/10000) (a : Label) (hx : x ∈ rear s a) :
    Far (turn x) ∧ Far (turn (turn x)) ∧ Far (turn (turn (turn x))) :=
  far_turn (rear_support pos sm a hx).1

theorem start (s : ℝ) (a : Label) : lead s a.owns ∈ rear s a := by
  cases a <;> simp [rear,lead,Label.owns]

theorem finish (s : ℝ) (a : Label) : short s ∈ rear s a := by
  cases a <;> simp [rear]

theorem caps (pos : 0 < s) (sm : s ≤ 1/10000) (p q : Bool)
    (z : V2) (hz : z ∈ after s x y p ∨ z ∈ before s x y q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = bend s x y t := by
  obtain ⟨d,e,_,_,_,_,_⟩ := grade_range pos sm
  rcases hz with a|b
  · cases p <;> simp [after] at a
    exact ⟨delta s,d.le,by linarith,a⟩
  · cases q <;> simp [before] at b
    exact ⟨1-delta s,by linarith,by linarith,b⟩

private theorem piece_support (pos : 0 < s) (sm : s ≤ 1/10000)
    (T : V2 → V2)
    (rot : ∀ x y t, T (bend s x y t) = bend s (T x) (T y) t)
    (lower : ∀ x ∈ rear s a, Box (T x) ∧ Supported s own (T x))
    (upper : ∀ y ∈ rear s b, Box (T (turn y)) ∧ Supported s own (T (turn y)))
    (spare : Far (T (short s)) ∨ Far (T (turn (lead s b.owns))))
    (z : V2) (hz : z ∈ piece s a b) : Supported s own (T z) := by
  simp only [piece,List.mem_append,or_assoc] at hz
  rcases hz with hx|hy
  · exact (lower _ hx).2
  obtain ⟨t,lo,hi,rfl⟩ := caps pos sm _ _ _ hy
  rw [rot]
  have l := lower _ (finish s a)
  have r := upper _ (start s b)
  exact bend_support pos sm l.1 r.1 spare l.2 r.2 lo hi

theorem ordinary_support (pos : 0 < s) (sm : s ≤ 1/10000)
    (z : V2) (hz : z ∈ corners (ordinary s a b c d)) : Supported s a.owns z := by
  have rear0 (x : V2) (hx : x ∈ rear s a) : Box x ∧ Supported s a.owns x :=
    ⟨(rear_support pos sm a hx).1.box,(rear_support pos sm a hx).2⟩
  have rear1 (x : V2) (hx : x ∈ rear s b) :
      Box (turn x) ∧ Supported s a.owns (turn x) := by
    have far := (far_rear pos sm b hx).1
    exact ⟨far.1,far.support pos sm⟩
  have rear2 (x : V2) (hx : x ∈ rear s c) :
      Box (turn (turn x)) ∧ Supported s a.owns (turn (turn x)) := by
    have far := (far_rear pos sm c hx).2.1
    exact ⟨far.1,far.support pos sm⟩
  have rear3 (x : V2) (hx : x ∈ rear s d) :
      Box (turn (turn (turn x))) ∧ Supported s a.owns (turn (turn (turn x))) := by
    have far := (far_rear pos sm d hx).2.2
    exact ⟨far.1,far.support pos sm⟩
  have rear4 (x : V2) (hx : x ∈ rear s a) :
      Box (turn (turn (turn (turn x)))) ∧ Supported s a.owns (turn (turn (turn (turn x)))) := by
    rw [fourth]
    exact rear0 _ hx
  simp only [corners,Set.mem_ofPred_eq,ordinary,List.mem_append,List.mem_map] at hz
  rcases hz with ((h|⟨x,h,rfl⟩)|⟨x,h,rfl⟩)|⟨x,h,rfl⟩
  · exact piece_support pos sm id (fun _ _ _ => rfl) rear0 rear1
      (.inr (far_rear pos sm b (start s b)).1) z h
  · exact piece_support pos sm turn (turn_bend s) rear1 rear2
      (.inl (far_rear pos sm b (finish s b)).1) x h
  · exact piece_support pos sm (turn ∘ turn) (by intros; simp [turn_bend]) rear2 rear3
      (.inl (far_rear pos sm c (finish s c)).2.1) x h
  · exact piece_support pos sm (turn ∘ turn ∘ turn) (by intros; simp [turn_bend]) rear3 rear4
      (.inl (far_rear pos sm d (finish s d)).2.2) x h

end VertexDecision.Lock.Plate

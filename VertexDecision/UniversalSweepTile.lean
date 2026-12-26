import VertexDecision.UniversalRegularGrid
import VertexDecision.UniversalSweepExact

noncomputable section
namespace VertexDecision.Universal.Regular.Space
open Flare
open Lock.Plate (StrictSide Perimeter Trail)
open Trace.Build (Leads follow)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false
open scoped Classical
variable {a b c e : Mode} {δ r : ℝ} {x y : V2}

def Near (r : ℝ) (x y : V2) := |x.1-y.1| < r ∧ |x.2-y.2| < r

def Free (a b c e : Mode) (x : V2) :=
  (x = pin → a = none) ∧ (x = turn pin → b = none) ∧
  (x = turn (turn pin) → c = none) ∧ (x = turn (turn (turn pin)) → e = none)

def Gap (a b c e : Mode) (x y : V2) :=
  Near (6/25) x y ∨ (Near 1 x y ∧ Free a b c e x ∧ Free a b c e y)

theorem Near.rotate (t : Near r x y) : Near r (turn x) (turn y) := by
  refine ⟨?_,t.1⟩
  change |-x.2 - -y.2| < r
  rw [neg_sub_neg,abs_sub_comm]
  exact t.2

theorem Free.rotate (t : Free b c e a x) : Free a b c e (turn x) := by
  have j : Function.Injective turn := by
    intro p q m
    simpa [fourth] using congrArg (turn ∘ turn ∘ turn) m
  refine ⟨fun h => t.2.2.2 (j (h.trans (fourth pin).symm)),fun h => t.1 (j h),
    fun h => t.2.1 (j h),fun h => t.2.2.1 (j h)⟩

theorem rot (t : Gap b c e a x y) : Gap a b c e (turn x) (turn y) :=
  t.imp Near.rotate (fun k => ⟨k.1.rotate,k.2.1.rotate,k.2.2.rotate⟩)

theorem loose (s : Small δ) : Free a b c e (start δ a) ∧ Free a b c e (finish δ a) := by
  have f (p : V2) (k : band p) (j : p = pin → a = none) : Free a b c e p := by
    refine ⟨j,?_,?_,?_⟩ <;> rintro rfl <;> norm_num [band,turn,pin] at k
  obtain ⟨l,t,_⟩ := ends s a
  refine ⟨f _ l ?_,f _ t ?_⟩ <;> rcases a with _|(_|_) <;>
    norm_num [start,finish,pin,Narrow.side,Narrow.profile,Fin.reduceSub,Prod.ext_iff]

theorem cut (s : Small δ) : Gap a b c e (finish δ a) (turn (start δ b)) := by
  refine .inr ⟨?_,(loose s).2,(Free.rotate (loose s).1)⟩
  obtain ⟨_,⟨i,j,l,k⟩,_,a⟩ := ends s a
  obtain ⟨⟨p,q,t,v⟩,_,b,_⟩ := ends s b
  simp only [Near,turn,abs_lt]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem across (s : Small δ) : Trail (Gap a b c e) (part δ a) (turn (start δ b)) := by
  cases a with
  | none => exact ⟨cut s,trivial⟩
  | some t =>
    refine ⟨.inl ?_,.inl ?_,.inl ?_,cut s,trivial⟩
    all_goals
      cases t <;> norm_num [Near,abs_lt,abs_of_pos s.pos,Narrow.side,Narrow.profile,Fin.reduceSub] <;>
        repeat' first | apply And.intro | linarith only [s.pos,s.cap]

theorem around (s : Small δ) : Trail (Gap a b c e)
    (tile δ a b c e) (start δ a) := by
  let S := Gap a b c e
  have edge1 : Trail S ((part δ b).map turn) (turn (turn (start δ c))) :=
    Trail.map turn (fun _ _ => rot) (across s)
  have edge2 : Trail S ((part δ c).map (turn ∘ turn)) (turn (turn (turn (start δ e)))) :=
    Trail.map (turn ∘ turn) (fun _ _ h => rot (rot h)) (across s)
  have edge3 : Trail S ((part δ e).map (turn ∘ turn ∘ turn)) (start δ a) := by
    rw [← fourth (start δ a)]
    exact Trail.map (turn ∘ turn ∘ turn) (fun _ _ h => rot (rot (rot h))) (across s)
  have h : ∀ (f : V2 → V2) (i : Mode) (l : List V2),
      ((part δ i).map f ++ l).head? = some (f (start δ i)) := by
    intro f i l
    cases i <;> rfl
  exact (across s).join (h turn b _) (edge1.join (h (turn ∘ turn) c _)
    (edge2.join (by simpa using h (turn ∘ turn ∘ turn) e []) edge3))


end VertexDecision.Universal.Regular.Space

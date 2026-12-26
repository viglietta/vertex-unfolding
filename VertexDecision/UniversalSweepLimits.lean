import VertexDecision.UniversalSweepAxis

noncomputable section
namespace VertexDecision.Universal.Sweep
open Flare Ten.End Ten.World
open Lock.Plate (StrictSide)
open Trace.Build (Leads)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {m : ℕ} [NeZero m] {g : Fin m → V2} {w : Fin m → ℝ}
    {b : ℝ} {T : Pose} {o : V2} {S : Set V2} {x y : V2}

def plain (o x : V2) : ℝ := if x = o then 6/25 else 36/25

def endAt (o z : V2) (d : ℝ) (x : V2) : ℝ :=
  if x = z then d else plain o x

theorem plain_pos (o x : V2) : 0 < plain o x := by unfold plain; split <;> norm_num

theorem end_pos (o z : V2) (p : 0 < b) (x : V2) : 0 < endAt o z b x := by
  rw [endAt]; split
  · exact p
  exact plain_pos o x

theorem inj (s : Strict g) (T : Pose) (o : V2) :
    Function.Injective (fun i => embed T o 1 (g i)) :=
  (Fabric.unique zero_lt_one).comp s.injective

theorem simple (s : Strict g) (T : Pose) (o : V2) (i : Fin m) :
    base i ≤ min (plain (embed T o 1 (g 2)) (embed T o 1 (g i)))
      (plain (embed T o 1 (g 2)) (embed T o 1 (g (i+1)))) := by
  have h (j : Fin m) : embed T o 1 (g j) = embed T o 1 (g 2) ↔ j = 2 :=
    (inj s T o).eq_iff
  have c : i+1 = 2 ↔ i=1 := by
    rw [show (2:Fin m) = 1+1 by
      apply Fin.ext
      simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_add_mod],add_left_inj]
  simp only [plain,base,h,c]
  split_ifs <;> norm_num <;> tauto

theorem special (s : Strict g) (T : Pose) (o : V2) (i j : Fin m)
    (d : ℝ) (sm : d ≤ 6/25) :
    (if i=j ∨ i+1=j then d else base i) ≤
      min (endAt (embed T o 1 (g 2)) (embed T o 1 (g j)) d (embed T o 1 (g i)))
        (endAt (embed T o 1 (g 2)) (embed T o 1 (g j)) d (embed T o 1 (g (i+1)))) := by
  have h (a : Fin m) : embed T o 1 (g a) = embed T o 1 (g j) ↔ a = j :=
    (inj s T o).eq_iff
  by_cases k : i=j ∨ i+1=j
  · rw [ite_eq_left k]
    apply le_min <;> unfold endAt plain <;> split_ifs <;> linarith
  obtain ⟨l,r⟩ := not_or.mp k
  simp only [endAt,h,l,r,or_self,ite_false]
  exact simple s T o i

theorem common {xs : List V2} (e : Lock.Plate.corners xs = embed T o 1 '' Set.range g)
    (s : Strict g) (a : Spans g base) (r : rational2 T.v)
    (wide : ExceedsWidth (body g) (36/25)) :
    Lens.Fits xs 1 (36/25) (plain (embed T o 1 (g 2))) T.v :=
  fits e s a r wide (by norm_num) _ (plain_pos _) (simple s T o)

theorem control {xs : List V2} (e : Lock.Plate.corners xs = embed T o 1 '' Set.range g)
    (s : Strict g) {j : Fin m} (a : Spans g (bar j)) (r : rational2 T.v)
    (wide : ExceedsWidth (body g) (36/25)) :
    Lens.Fits xs 1 (36/25) (endAt (embed T o 1 (g 2)) (embed T o 1 (g j)) Beam.limit) T.v := by
  refine fits e s a r wide (by norm_num) _ (end_pos _ _ (by norm_num [Beam.limit,Lock.Plate.thin])) ?_
  intro i
  rw [bar,show (19/100000000000:ℝ) = Beam.limit by norm_num [Beam.limit,Lock.Plate.thin]]
  exact special s T o i j _ (by norm_num [Beam.limit,Lock.Plate.thin])

end VertexDecision.Universal.Sweep

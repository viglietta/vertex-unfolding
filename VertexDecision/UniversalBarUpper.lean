import VertexDecision.UniversalBarRod

noncomputable section
namespace VertexDecision.Universal.Bar
open Flare Node
open Trace.Build (Motion)

variable {F : Type} {D : Board F} {M : F → Motion} {s : ℤ}

def upside (p : XY) : XY := (p.1,-p.2)

def pair (e : Node → F) (s : ℤ) (o : Node → XY) (i : Node) : Pin F :=
  ⟨e (parent i),e i,point s (o (parent i)) (upside (joint i)),point s (o i) (upside (joint i))⟩

def upperFront (b : Bool) : List XY :=
  [(0,0),hand b (10000000,-20000000),hand b (10000000,5000000)]

structure Upper (D : Board F) (s : ℤ) where
  node : Node ↪ F
  offset : Node → XY
  front : ∀ b, ∀ p ∈ upperFront b,
    point s (offset (arm b 17)) p ∈ D.corners (node (arm b 17))
  pins : ∀ i, i ≠ stem → pair node s offset i ∈ D.pins
  welds : ∀ i, i ≠ stem → (node (parent i),node i) ∈ D.welds ∨
    (node i,node (parent i)) ∈ D.welds

namespace Upper

variable (u : Upper D s) (w : Install D s)

def sight (M : F → Motion) (i : Node) (p : XY) :=
  (M (u.node i)).go (realPt (point s (u.offset i) p))

theorem same (h : D.rigid M) (i : Node) : u.sight M i = u.sight M stem := by
  apply upward (P:=fun j => u.sight M j = u.sight M stem) rfl _ i
  intro j hj ih
  have a : (M (u.node (parent j))).u = (M (u.node j)).u ∧
      (M (u.node (parent j))).v = (M (u.node j)).v := by
    rcases u.welds j hj with k|k
    · exact h.2 _ k
    exact ⟨(h.2 _ k).1.symm,(h.2 _ k).2.symm⟩
  have eq := h.1.1 _ (u.pins j hj)
  let x := upside (joint j)
  change u.sight M (parent j) x = u.sight M j x at eq
  rw [← ih]
  funext p
  have changeBase (n : Node) : u.sight M n p =
      u.sight M n x + Lock.place (M (u.node n)).u (M (u.node n)).v
        ((s:ℝ) • (realPt p-realPt x)) := by
    apply Prod.ext <;>
      simp [sight,Motion.go,Lock.Plate.world,Lock.place,point,realPt] <;> ring
  rw [changeBase,changeBase,eq,a.1,a.2]

structure Parallel (u : Upper D s) (w : Install D s) (M : F → Motion) (q : V2) : Prop where
  uAxis : (M (u.node stem)).u = (w.frame M stem).u
  vAxis : (M (u.node stem)).v = (w.frame M stem).v
  center : w.chart M (u.sight M stem 0) = q

variable {u : Upper D s} {w : Install D s} {q : V2}

theorem Parallel.image (a : u.Parallel w M q) (h : D.rigid M) (i : Node) (p : XY) :
    w.chart M (u.sight M i p) = q+localPoint p := by
  rw [u.same h i]
  have eq : u.sight M stem p = u.sight M stem 0 +
      Lock.place (w.frame M stem).u (w.frame M stem).v (units s • localPoint p) := by
    apply Prod.ext <;>
      simp [sight,Motion.go,Lock.Plate.world,Lock.place,point,realPt,a.uAxis,a.vAxis,units,localPoint]
      <;> ring
  let T := w.frame M stem
  have d : u.sight M stem 0 + Lock.place T.u T.v (units s • localPoint p) =
      T.go (T.back (u.sight M stem 0)+ units s • localPoint p) := by
    have lin (z y : V2) : T.go (z+y) = T.go z + Lock.place T.u T.v y := by
      apply Prod.ext <;> simp [Motion.go,Lock.Plate.world,Lock.place] <;> ring
    rw [lin,Motion.restore]
  rw [eq,d,Install.chart]
  change (units s)⁻¹ • T.back (T.go _) = _
  rw [Motion.invert,smul_add,inv_smul_smul₀ w.positive.ne']
  exact congrArg (· + localPoint p) a.center

theorem Parallel.hit (a : u.Parallel w M q) (h : D.rigid M) (b : Bool)
    {p : XY} (t : p ∈ upperFront b) :
    q+localPoint p ∈ w.area M (u.node (arm b 17)) := by
  rw [← a.image h (arm b 17)]
  exact w.within M (u.front b p t)

theorem Parallel.jaws (a : u.Parallel w M q) (h : D.rigid M) {z : V2}
    (hz : Socket.jaws 1 (1/2) z) : ∃ b, blocked (w.area M (u.node (arm b 17))) (q+z) := by
  obtain ⟨r,l,m,hr,hl,hm,hs,rfl⟩ := hz
  obtain ⟨b,e⟩ : ∃ b, Lock.Plate.hand b = r := by
    rcases hr with rfl|rfl
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  let A := w.area M (u.node (arm b 17))
  have o : q ∈ A := by
    have j := a.hit h b (p:=(0,0)) (by simp [upperFront])
    have eq : localPoint (0,0) = 0 := by apply Prod.ext <;> simp [localPoint]
    rwa [eq,add_zero] at j
  have i : q+((r,-2):V2) ∈ A := by
    have j := a.hit h b (p:=hand b (10000000,-20000000)) (by simp [upperFront])
    have eq : localPoint (hand b (10000000,-20000000)) = (r,-2) := by
      rw [← e]; cases b <;> norm_num [localPoint,hand,Lock.Plate.hand]
    rwa [eq] at j
  have j : q+((r*1,1/2):V2) ∈ A := by
    have k := a.hit h b (p:=hand b (10000000,5000000)) (by simp [upperFront])
    have eq : localPoint (hand b (10000000,5000000)) = (r*1,1/2) := by
      rw [← e]; cases b <;> norm_num [localPoint,hand,Lock.Plate.hand]
    rwa [eq] at k
  refine ⟨b,Lock.Plate.volume o i j ?_,Lock.Plate.hull_three o i j hl hm hs⟩
  rw [add_sub_cancel_left,add_sub_cancel_left,← e]
  cases b <;> norm_num [Plane.det,Lock.Plate.hand]

theorem Parallel.exclude (a : u.Parallel w M q) (h : D.rigid M) {i : F}
    (ne : ∀ b, i ≠ u.node (arm b 17)) {z : V2}
    (inside : q+z ∈ interior (convexHull ℝ (w.area M i))) :
    ¬ Socket.jaws 1 (1/2) z := by
  intro e
  obtain ⟨b,vol,k⟩ := a.jaws h e
  exact (Lock.Plate.split (w.apart h.1 (ne b)) ⟨_,inside⟩ vol).excludes k inside

end Upper
end VertexDecision.Universal.Bar

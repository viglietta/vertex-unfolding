import VertexDecision.RetreatRows

noncomputable section
namespace VertexDecision.UniversalWrite
open Flare Branches Retreat Filter _root_.Topology

structure Arm where
  base : V2
  u : V2
  v : V2
  vel : V2
  span : Plane.det u v ≠ 0

def spin (a b x : V2) : V2 :=
  let r := aim a b
  (r.1*x.1-r.2*x.2,r.2*x.1+r.1*x.2)

theorem spin_self {u : V2} (h : 0 < sq2 u) (x : V2) : spin u u x = x := by
  have eq : aim u u = (1,0) := by
    apply Prod.ext
    · exact div_self h.ne'
    simp [aim,Plane.det,mul_comm]
  simp [spin,eq]

theorem spin_seek {u v : V2} (h : 0 < sq2 u) (e : sq2 v = sq2 u) :
    ∃ a : Turn, a.act u = v ∧ a.c = (aim u v).1 ∧ a.s = (aim u v).2 ∧
      ∀ x, spin u v x = a.act x := by
  obtain ⟨a,f,g,k⟩ := seek h e
  exact ⟨a,f,g,k,fun x => by simp only [spin,Turn.act,← g,← k]⟩

theorem spin_cont (u x : V2) : Continuous (fun y => spin u y x) := by
  simp only [spin,aim,Plane.det,dot2]
  fun_prop

namespace Arm

variable (A : Arm)

def mid := A.base + A.u
def tip := A.mid + A.v

def reach (t : ℝ) := A.u + A.v + t • A.vel
def front (t : ℝ) := elbow A.u A.v (A.reach t)
def back (t : ℝ) := A.reach t - A.front t

theorem reach_zero : A.reach 0 = A.u + A.v := by simp [reach]

theorem front_zero : A.front 0 = A.u := by
  rw [front,reach_zero,elbow_center (near_centers A.span).2.2.1]

theorem back_zero : A.back 0 = A.v := by
  rw [back,front_zero,reach_zero,add_sub_cancel_left]

theorem reach_cont : Continuous A.reach := by unfold reach; fun_prop

theorem front_cont : ContinuousAt A.front 0 := by
  have h : ContinuousAt (elbow A.u A.v) (A.reach 0) := by
    rw [reach_zero]
    exact elbow_continuous (near_centers A.span).2.2.1
  exact h.comp A.reach_cont.continuousAt

theorem back_cont : ContinuousAt A.back 0 :=
  A.reach_cont.continuousAt.sub A.front_cont

def Works (t : ℝ) (P : Turn → Prop) : Prop :=
  ∃ a b : Turn, a.act A.u = A.front t ∧ b.act A.v = A.back t ∧
    (∀ x, spin A.u (A.front t) x = a.act x) ∧
    (∀ x, spin A.v (A.back t) x = b.act x) ∧
    P a ∧ P (rel a b) ∧ P (undo b)

theorem Works.weaken {A : Arm} {t : ℝ} {P Q : Turn → Prop} (h : A.Works t P)
    (f : ∀ k, P k → Q k) : A.Works t Q := by
  obtain ⟨a,b,e,d,i,j,k,l,m⟩ := h
  exact ⟨a,b,e,d,i,j,f _ k,f _ l,f _ m⟩

theorem works_near {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝 0, A.Works t (near δ) := by
  obtain ⟨hu,hv,hw,hd⟩ := near_centers A.span
  have p : Continuous sq2 := by unfold sq2 dot2; fun_prop
  have q : Continuous (disc A.u A.v) := by unfold disc shadow sq2 dot2; fun_prop
  have r : Tendsto A.reach (𝓝 0) (𝓝 (A.u+A.v)) := by
    simpa only [reach_zero] using A.reach_cont.tendsto 0
  have front := aiming hu d (elbow_continuous (u:=A.u) (v:=A.v) hw) (elbow_center hw)
  have back : ContinuousAt (fun z => z - elbow A.u A.v z) (A.u+A.v) :=
    continuousAt_id.sub (elbow_continuous hw)
  have tail := aiming hv d back (by rw [elbow_center hw,add_sub_cancel_left])
  filter_upwards [(p.continuousAt.tendsto.comp r).eventually (lt_mem_nhds hw),
    (q.continuousAt.tendsto.comp r).eventually (lt_mem_nhds hd),
    r.eventually front,r.eventually tail] with t hp hq l k
  obtain ⟨u',v'⟩ := circles (w:=A.reach t) (u:=A.u) (v:=A.v) hp (le_of_lt hq)
  obtain ⟨a,au,ac,as',x⟩ := spin_seek (v:=A.front t) hu u'
  obtain ⟨b,bv,bc,bs,y⟩ := spin_seek (v:=A.back t) hv v'
  change 999/1000 ≤ (aim A.u (A.front t)).1 ∧ |(aim A.u (A.front t)).2| < δ/3 at l
  change 999/1000 ≤ (aim A.v (A.back t)).1 ∧ |(aim A.v (A.back t)).2| < δ/3 at k
  rw [← ac,← as'] at l
  rw [← bc,← bs] at k
  refine ⟨a,b,au,bv,x,y,⟨by linarith only [l.1],by linarith only [l.2,d]⟩,
    rel_small l.1 k.1 l.2 k.2,⟨?_,?_⟩⟩
  · change 99/100 ≤ b.c
    linarith only [k.1]
  change |-b.s| < δ
  rw [abs_neg]
  linarith only [k.2,d]

end Arm

inductive Stage
  | fixed
  | first (A : Arm)
  | second (A : Arm)
  | last (A : Arm)

namespace Stage

def move (t : ℝ) (x : V2) : Stage → V2
  | fixed => x
  | first A => A.base + spin A.u (A.front t) (x-A.base)
  | second A => A.base + A.front t + spin A.v (A.back t) (x-A.mid)
  | last A => x + t • A.vel

def pose (s : Stage) (t : ℝ) (x : V2) := move t x s

def Works (t : ℝ) (P : Turn → Prop) : Stage → Prop
  | fixed => True
  | first A | second A | last A => A.Works t P

theorem works_near (s : Stage) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝 0, Works t (near δ) s := by
  cases s with
  | fixed => exact Eventually.of_forall (fun _ => trivial)
  | first A | second A | last A => exact A.works_near d

theorem Works.weaken {s : Stage} {t : ℝ} {P Q : Turn → Prop} (h : Works t P s)
    (f : ∀ k, P k → Q k) : Works t Q s := by
  cases s with
  | fixed => trivial
  | first A | second A | last A => exact Arm.Works.weaken (A:=A) h f

theorem start (s : Stage) (x : V2) : s.pose 0 x = x := by
  cases s with
  | fixed => rfl
  | first A =>
    change A.base + spin A.u (A.front 0) (x-A.base) = x
    rw [A.front_zero,spin_self (near_centers A.span).1,add_sub_cancel]
  | second A =>
    change A.base + A.front 0 + spin A.v (A.back 0) (x-A.mid) = x
    rw [A.front_zero,A.back_zero,spin_self (near_centers A.span).2.1,Arm.mid,add_sub_cancel]
  | last A => simp [pose,move]

theorem cont (s : Stage) (x : V2) : ContinuousAt (fun t => s.pose t x) 0 := by
  cases s with
  | fixed => exact continuousAt_const
  | first A =>
    exact (continuousAt_const (y:=A.base)).add
      ((spin_cont A.u (x-A.base)).continuousAt.comp A.front_cont)
  | second A =>
    exact ((continuousAt_const (y:=A.base)).add A.front_cont).add
      ((spin_cont A.v (x-A.mid)).continuousAt.comp A.back_cont)
  | last A => simp only [pose,move]; fun_prop

end Stage
end VertexDecision.UniversalWrite

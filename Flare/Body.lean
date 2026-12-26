import Flare.Rims
import Flare.Metric

noncomputable section
namespace Flare.Stack
open Sections Rims Filter

structure Body (n : ℕ) where
  b : Rims n
  a : Vertex n → Rays
  good : ∀ v, b.suitable v (a v)
  t : ℝ
  L : ℝ
  ht : 0 < t
  hL : 0 < L

namespace Body
variable {n : ℕ} (m : Body n)

def pos (v : Vertex n) := Metric.position m.b.p m.b.r m.b.s m.a m.L v
def pointAt (x : Slot n) := stretch m.t (m.pos x.1 x.2)
def face := Metric.stretched m.t (Metric.mesh m.b.core m.pos)
def localMap (v : Vertex n) :=
  stretch m.t ∘ ((m.a v).frame (m.b.p v) (m.b.r v) (m.b.s v)).map
def param (v : Vertex n) := (m.a v).param m.L m.hL

theorem placed (v : Vertex n) (x : Corner) :
    m.pointAt (v,x) = m.localMap v ((m.param v).point x) :=
  congrArg (stretch m.t) ((m.a v).position _ _ _ m.hL x).symm

theorem frame (v : Vertex n) : Transports (m.localMap v) := by
  apply (stretch_transports m.ht.ne').comp
  apply (m.a v).frame_transports _ _ _ (axis v) (m.b.independent v)
  · exact (m.b.level v 0).trans (m.b.level v 1).symm
  · exact (m.b.level v 1).trans (m.b.level v 2).symm
  · simpa using (m.good v |>.1 .A (by decide)).1

theorem panel (v : Vertex n) (f : Panel) :
    m.face (.inr (v,f)) = (m.param v).placed (m.localMap v) f := by
  funext x
  exact propext (Metric.panel_iff_placed _ _ _ _ _ m.hL _ _ _)

theorem at_rim (v : Vertex n) {x : Corner} (h : rim x) :
    m.pos v x = m.b.pt v (index x) := by
  rw [show m.pos v x = _ from ((m.a v).position (m.b.p v) (m.b.r v) (m.b.s v) m.hL x).symm,
    (m.a v).rim_position _ _ _ m.hL h]
  rcases h with rfl|rfl|rfl <;> rfl

theorem inside (v w : Vertex n) (x : Corner) :
    0 < dot3 (sector v w) (m.pos v x) := by
  rw [show m.pos v x = _ from ((m.a v).position (m.b.p v) (m.b.r v) (m.b.s v) m.hL x).symm]
  exact (m.a v).inside _ _ _ _ m.hL (m.b.sector_pos v w 0) (m.b.sector_pos v w 1)
    (m.b.sector_pos v w 2) (fun y h => ((m.good v).1 y h).2.1 w) x

theorem opp {v w : Vertex n} (h : v ≠ w) (x : Corner) :
    dot3 (sector v w) (m.pos w x) < 0 := by
  have u := m.inside w v x
  simp only [sector,ite_eq_right h,ite_eq_right h.symm,dot3,Prod.fst_sub,Prod.snd_sub] at *
  linarith

theorem separate : Metric.Separate m.pos := by
  intro v w i j eq
  by_contra h
  have a := m.inside v w i
  rw [eq] at a
  exact a.not_ge (m.opp h j).le

theorem injective : Function.Injective m.pointAt := by
  rintro ⟨v,x⟩ ⟨w,y⟩ h
  have e := m.separate v w x y ((stretch_transports m.ht.ne').injective h)
  subst w
  rw [m.placed,m.placed] at h
  have hi := (m.param v).injective ((m.frame v).injective h)
  rw [hi]

theorem rational (aq : ∀ v, (m.a v).rational) (tq : ScalarQ m.t) (lq : ScalarQ m.L)
    (x : Slot n) : PointQ (m.pointAt x) := by
  obtain ⟨v,k⟩ := x
  have h : PointQ (originAt (m.b.p v) (m.b.r v) (m.b.s v) k) := by
    have oq (p r s : V3) (a : PointQ p) (b : PointQ r) (c : PointQ s) :
        PointQ (originAt p r s k) := by
      cases k <;> simp only [originAt] <;> assumption
    exact oq _ _ _ (m.b.ptQ v 0) (m.b.ptQ v 1) (m.b.ptQ v 2)
  have a : ScalarQ (advance k) := by
    unfold advance
    split
    · exact ScalarQ.one
    · exact ScalarQ.zero
  have d := Rays.dir_rat (aq v) ((m.b.ptQ v 1).sub (m.b.ptQ v 0))
    ((m.b.ptQ v 2).sub (m.b.ptQ v 1)) k
  exact PointQ.stretch tq (h.add (PointQ.smul (lq.add a) d))

theorem exists_body (n : ℕ) :
    ∃ m : Body n, (∀ x, PointQ (m.pointAt x)) ∧ Nonempty (Bounds m.face) := by
  obtain ⟨b⟩ := rims_exist n
  choose a aq ha using b.rays
  let R := Metric.ofSections b.p b.r b.s a (fun v => (ha v).2)
    (fun v => ⟨axis v,axis_flat v,fun k hk => ((ha v).1 k hk).1⟩)
  have cover : ∀ f p, b.core f p → ∃ i : Vertex n × Fin 3, b.pt i.1 i.2 = p := by
    rintro f p ⟨v,k,_,e⟩
    exact ⟨(v,index k),e⟩
  have sep : ∀ L, 0 < L → Metric.Separate (Metric.position b.p b.r b.s a L) := by
    intro L hL
    exact (Body.mk b a ha 1 L one_pos hL).separate
  have z := Metric.eventually_bounds (fun i : Vertex n × Fin 3 => b.pt i.1 i.2)
    cover R ((eventually_gt_atTop (0:ℝ)).mono sep)
  obtain ⟨t,tq,ht,u⟩ := rational_eventually ((eventually_gt_atTop (0:ℝ)).and z)
  obtain ⟨L,lq,hL,H⟩ := rational_eventually ((eventually_gt_atTop (0:ℝ)).and u)
  let m := Body.mk b a ha t L ht hL
  exact ⟨m,m.rational aq tq lq,H⟩

theorem encoded (f : Sheet n) (p : V3) :
    m.face f p ↔ ∃ x, Uses m.b.o f x ∧ m.pointAt x = p := by
  rcases f with f|⟨v,g⟩
  · constructor
    · rintro ⟨q,⟨v,k,h,rfl⟩,rfl⟩
      exact ⟨(v,k),h,congrArg (stretch m.t) (m.at_rim v h.1)⟩
    · rintro ⟨⟨v,k⟩,h,rfl⟩
      change holds m.b.o f v k at h
      exact ⟨_,⟨v,k,h,rfl⟩,congrArg (stretch m.t) (m.at_rim v h.1).symm⟩
  · constructor
    · rintro ⟨q,⟨k,h,rfl⟩,rfl⟩
      exact ⟨(v,k),⟨rfl,h⟩,rfl⟩
    · rintro ⟨⟨w,k⟩,⟨rfl,h⟩,rfl⟩
      exact ⟨_,⟨k,h,rfl⟩,rfl⟩

theorem outside (v : Vertex n) {k : Corner} (h : ¬ rim k) :
    m.b.height < dot3 (axis v) (m.pos v k) := by
  have e := (m.a v).beyond (m.b.p v) (m.b.r v) (m.b.s v) (axis v) m.hL
    ((m.b.level v 0).trans (m.b.level v 1).symm)
    ((m.b.level v 1).trans (m.b.level v 2).symm) (fun x hx => ((m.good v).1 x hx).1) k
  rw [ite_eq_right h,(m.a v).position, p,m.b.level] at e
  exact e

theorem core_plane (f : Facet n) {x : V3} (h : m.b.core f x) :
    dot3 (m.b.wall f) x = offset f := by
  obtain ⟨v,k,h,rfl⟩ := h
  exact (m.b.supports f v (index k)).2.mpr (by rwa [tip_index k h.1])

theorem core_low (f : Facet n) (v : Vertex n) {x : V3} (h : m.b.core f x) :
    dot3 (axis v) x ≤ m.b.height := by
  obtain ⟨w,k,_,rfl⟩ := h
  by_cases e : v = w
  · subst w
    exact (m.b.level _ _).le
  exact (m.b.off e _).le

theorem panel_corner (v : Vertex n) (g : Panel) {p : V3} :
    m.face (.inr (v,g)) p ↔ ∃ k ∈ vertices g, m.pointAt (v,k) = p := by
  constructor
  · rintro ⟨_,⟨k,h,rfl⟩,rfl⟩
    exact ⟨k,h,rfl⟩
  · rintro ⟨k,h,rfl⟩
    exact ⟨_,⟨k,h,rfl⟩,rfl⟩

end Body
end Flare.Stack

import VertexDecision.DiskTip
import VertexDecision.Separation

noncomputable section
namespace VertexDecision.DiskSection.Chart
open Flare DiskArms Separation

def rim (c : Chart) : Set V3 := Set.range c.anchor
def points (c : Chart) (t : ℝ) (W : V3) : Set V3 := Set.range (c.pos t W)

variable {c : Chart} {q t : ℝ} {W : V3}

theorem panel_subset (c : Chart) (t : ℝ) (W : V3) (f : DiskMap.Panel) :
    {x | c.panel t W f x} ⊆ c.points t W := by
  rw [c.corners]
  rintro _ ⟨i,_,rfl⟩
  exact ⟨i,rfl⟩

theorem Allowed.rays (h : c.Allowed q t W) (tp : 0 < t) (ok : c.Valid q) :
    ∀ x ∈ c.points t W, x ∈ c.rim ∨ ∃ r v : V3, ∃ u : ℝ,
      r ∈ c.rim ∧ x = r + u • v ∧ 0 < u ∧ Speed c.M v ∧
      4*q*|v.2.1-c.drift*v.2.2| ≤ v.2.2 := by
  rintro _ ⟨i|(_|i),rfl⟩
  · exact .inl ⟨i,rfl⟩
  · obtain ⟨T,hi,j,rfl,_⟩ := h
    exact .inr ⟨c.O,velocity c.g 0 (c.tipDrift q j),T,⟨0,by simp [anchor,world]⟩,
      c.candidate_ray q T j,tp.trans hi,ok.tip_rate j,ok.tip_interval j⟩
  · exact .inr ⟨c.foot i,c.rate i,t,⟨_,(c.foot_eq i).symm⟩,rfl,tp,ok.speed i,ok.interval i⟩

theorem Allowed.bounded (h : c.Allowed q t W) (tp : 0 < t) (ok : c.Valid q)
    {S : Set V3} (sub : S ⊆ c.points t W) : BoundedLift c.M c.rim S := by
  intro x hx
  rcases h.rays tp ok x (sub hx) with a|⟨r,v,u,hr,e,up,spd,_⟩
  · exact .inl a
  · exact .inr ⟨r,v,u,.vertex hr,e,up,spd.lift c.big⟩

theorem Allowed.drifts (h : c.Allowed q t W) (tp : 0 < t) (ok : c.Valid q)
    {S : Set V3} (sub : S ⊆ c.points t W) :
    Drifting (c.drift-1/(4*q)) (c.drift+1/(4*q)) c.rim S := by
  intro x hx
  rcases h.rays tp ok x (sub hx) with a|⟨r,v,u,hr,e,up,spd,int⟩
  · exact .inl a
  · have qp : 0 < 4*q := by linarith only [ok.many]
    have small := abs_le.mp ((le_div_iff₀' qp).mpr int)
    refine .inr ⟨r,v,u,.vertex hr,e,up,(spd.lift c.big).1,?_⟩
    rw [sub_mul,add_mul,div_mul_eq_mul_div,one_mul]
    constructor <;> linarith only [small.1,small.2]

theorem Allowed.proper_core (h : c.Allowed q t W) (tp : 0 < t) (ok : c.Valid q)
    {F : Set V3} (wall : Screen c.M F c.rim) (f : DiskMap.Panel) (x : V3) :
    Hull (· ∈ F) x ∧ Hull (c.panel t W f) x ↔
      Hull (fun y => y ∈ F ∧ c.panel t W f y) x :=
  wall.proper (by linarith only [c.big]) (h.bounded tp ok (c.panel_subset t W f)) x

theorem Allowed.disjoint {d : Chart} {s t' : ℝ} {W' : V3}
    (h : c.Allowed q t W) (k : d.Allowed q t' W') (tp : 0 < t) (tp' : 0 < t')
    (ok : c.Valid q) (ok' : d.Valid q)
    (a : c.drift+1/(4*q) ≤ s) (b : s ≤ d.drift-1/(4*q))
    (strict : ∀ i j, (driftPlane s).atPt (c.anchor i) < (driftPlane s).atPt (d.anchor j))
    (f g : DiskMap.Panel) (x : V3) :
    Hull (c.panel t W f) x → Hull (d.panel t' W' g) x → False := by
  intro r u
  apply lt_irrefl ((driftPlane s).atPt x)
  refine drift_separated (h.drifts tp ok (c.panel_subset t W f))
    (k.drifts tp' ok' (d.panel_subset t' W' g)) a b ?_ r u
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact strict i j

end VertexDecision.DiskSection.Chart

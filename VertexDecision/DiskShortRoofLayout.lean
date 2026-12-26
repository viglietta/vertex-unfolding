import VertexDecision.DiskShortRoofTurn

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

variable [Fintype D] {H : Type} {walls : H → V3 → Prop} {rim : D → Fin 3 → V3} {rank : D → ℝ}
    {b : Batch D} {g : D → Fin 3} {W' : D → V3} {mir : D → Bool}
    {slot : End E → Index} {unit : E → Design M B}
open Profile.Path

def Jar.relabel {M' : ℝ} (k : Jar M' t o) (e : M' = M) : Jar M t o where
  full := k.full
  atPin := k.atPin
  accepts := k.accepts
  start := k.start
  cover := k.cover
  bounded := e ▸ k.bounded
  top := e ▸ k.top
  free := k.free
  gap := k.gap
  high := k.high

structure Layout (m : Dock D E) (b : Batch D) (g : D → Fin 3) (W' : D → V3)
    (slot : End E → Index) (mir : D → Bool) (unit : E → Design M B)
    (R : E → V2 → V2) (F : D → ShortBand.Panel → Pt → V2) : Prop where
  rotations : ∀ e, rigid (R e)
  wires : ∀ e f, e ≠ f → Disjoint (R e '' (unit e).region) (R f '' (unit f).region)
  metric : ∀ d, StrictTree.Metric ((profile b g d).pos (b.t d) (W' d)) (has (g d)) (F d)
  signs : ∀ d, facesUp (profile b g d) (F d) (mir d)
  route : ∀ d, StrictTree.Exact (has (g d)) (F d) (tree (slot (entry m d)))
  gap : ∀ d f, d ≠ f → ∀ i j, Disjoint (shape (profile b g d) (F d) i)
    (shape (profile b g f) (F f) j)
  joints : ∀ v : End E, R v.1 ((unit v.1).endPt v.2) =
    seat (profile b g (m.G.port v)) (F (m.G.port v)) (slot v)
  hits : ∀ e d i x, x ∈ R e '' (unit e).region → x ∈ shape (profile b g d) (F d) i →
    ∃ k : Bool, d = m.G.port (e,k) ∧ i = side (slot (e,k)) ∧ x = R e ((unit e).endPt k)

theorem run (h : Global M q walls rim rank b g W') (time : m.Descending M B N b.t)
    (bp : 0 < B) (count : 2 ≤ N) (slot : End E → Index)
    (distinct : ∀ u v, m.G.port u = m.G.port v → slot u = slot v → u = v)
    (fair : ∀ v, triangle (profile b g (m.G.port v)) (slot v))
    (mir : D → Bool) (unit : E → Design M B) :
    ∃ R F, Layout m b g W' slot mir unit R F := by
  have tp := h.valid.positive
  have ok (d : D) : (profile b g d).C.Valid q := (h.valid.ready d).valid
  have eq (d : D) : (profile b g d).C.M = M := (h.valid.ready d).scale
  have top (d : D) : Apex (profile b g d) q (b.t d) (W' d) := by
    unfold Apex
    rw [eq]
    exact h.tip d
  have start (d : D) : triangle (profile b g d) (slot (entry m d)) := by
    have t := fair (entry m d)
    rwa [arrive] at t
  let s := fun d => Classical.choice ((h.works d).paths (slot (entry m d)) (0 : V2))
  choose Y p using fun d => stage (s d) (tp d)
  let k := fun d => (p d).jar (h.close d) (ok d) (tp d) (top d) (start d) (mir d)

  let H : Rig m M B b.t N := ⟨h.valid.space.big,bp,count,time,slot,distinct,
    fun d => (k d).relabel (eq d),fair,unit⟩
  obtain ⟨R,S,a⟩ := glue H
  let F := fun d => rotate (S d) (mir d) (Y d)
  have hit (d i) {x} (hx : x ∈ shape (profile b g d) (F d) i) :
      x ∈ S d '' (H.jar d).full := by
    unfold F at hx
    rw [changed _ (a.straight d)] at hx
    obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hx
    exact ⟨_,⟨_,⟨i,hy⟩,rfl⟩,rfl⟩
  have traits (d) := (p d).transport (mir d) (a.straight d)
  refine ⟨R,F,a.stable,a.apart,fun d => (traits d).1,fun d => (traits d).2.1,
    fun d => (traits d).2.2,?_,a.join,?_⟩
  · exact fun d f ne i j => (a.separated d f ne).mono (fun _ => hit d i) (fun _ => hit f j)
  intro e d i x hx hy
  obtain ⟨w,rfl,z⟩ := a.contacts _ _ _ hx (hit d i hy)
  refine ⟨w,rfl,?_,z⟩
  let d := m.G.port (e,w)
  have pt : x = S d (flip (mir d) (seat (profile b g d) (Y d) (slot (e,w)))) :=
    z.trans (a.join (e,w))
  unfold F at hy
  rw [changed _ (a.straight _)] at hy
  obtain ⟨_,⟨y,u,rfl⟩,rfl⟩ := hy
  have h1 := (a.straight d).inj pt
  have h2 : Function.Injective (flip (mir d)) := Function.LeftInverse.injective
    (g:=flip (mir d)) (flip_back (mir d))
  exact (p d).unique (h.close d) (ok d) (tp d) ((h2 h1) ▸ u)

end VertexDecision.DiskSection.ShortBand.Profile.Roof

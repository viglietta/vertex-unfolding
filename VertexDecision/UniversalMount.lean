import VertexDecision.UniversalChart

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build Ten.World RealSystem Cap Relation

variable {F U K R : Type} {A : Pins U K R} {C g : R → V2} {k : ℝ} {D : Board F}
  {m l b : ℕ}

def atCorner (o : V2) (d : ℝ) (p : XY) := o + d • realPt p

def Tie (a c : Plate A C k) (p q : V2) :=
  p ∈ a.corners ∧ q ∈ c.corners ∧ ∃ j : K,
    (a.loc p = A.pin (.inl j) ∧ c.loc q = A.pin (.inr j)) ∨
    (a.loc p = A.pin (.inr j) ∧ c.loc q = A.pin (.inl j))

structure Mount (D : Board F) (A : Pins U K R) (C : R → V2) (k : ℝ) (m : ℕ) where
  piece : F → Plate A C k
  unit : ℝ
  offset : F → V2
  positive : 0 < k
  metric : 0 < unit
  separate : Function.Injective (fun i => (piece i).id)
  core : ∀ i, ∀ p ∈ D.corners i, atCorner (offset i) unit p ∈ (piece i).face
  pins : ∀ p ∈ D.pins, Tie (piece p.src) (piece p.dst)
    (atCorner (offset p.src) unit p.left) (atCorner (offset p.dst) unit p.right)
  joints : ∀ w ∈ D.welds, Splice (piece w.1) (piece w.2) m

def convert (X : Pose) (o : V2) (d : ℝ) : Motion :=
  ⟨d⁻¹ • X.view o,X.u,X.v,X.axes⟩

theorem convert_point (X : Pose) (o : V2) {d : ℝ} (h : 0 < d) (p : XY) :
    d • (convert X o d).go (realPt p) = X.view (atCorner o d p) := by
  apply Prod.ext <;> simp [convert,Motion.go,Lock.Plate.world,Lock.place,Pose.view,atCorner]
    <;> field_simp <;> ring

theorem convert_matrix (X : Pose) (o : V2) (d : ℝ) :
    array (convert X o d) = matrix X := by
  funext i j
  cases i <;> cases j <;> rfl

theorem Tie.matching {a c : Plate A C k} {X Y : Pose} {p q : V2}
    (t : Tie a c p q) (paper : A.Copy C g) (x : a.Fits g X) (y : c.Fits g Y) :
    X.view p = Y.view q := by
  obtain ⟨hp,hq,j,eq⟩ := t
  rw [x p hp,y q hq]
  rcases eq with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f,paper.pin]

namespace Mount

variable (w : Mount D A C k m) {X : F → Pose}

def motion (w : Mount D A C k m) (X : F → Pose) (i : F) :=
  convert (X i) (w.offset i) w.unit

theorem member (i : F) {z : V2} (h : z ∈ placed (w.motion X i) (D.corners i)) :
    w.unit • z ∈ (X i).view '' (w.piece i).face := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨_,w.core i p hp,(convert_point (X i) (w.offset i) w.metric p).symm⟩

theorem layout (paper : A.Copy C g) (fit : ∀ i, (w.piece i).Fits g (X i)) :
    D.layout (w.motion X) := by
  constructor
  · intro p hp
    have a := (w.pins p hp).matching paper (fit p.src) (fit p.dst)
    rw [← convert_point _ _ w.metric,← convert_point _ _ w.metric] at a
    simpa only [motion,inv_smul_smul₀ w.metric.ne'] using congrArg (fun v : V2 => w.unit⁻¹ • v) a
  intro i j ne
  obtain ⟨n,t,h,p,q⟩ := Plate.clear w.positive paper (w.separate.ne ne) (fit i) (fit j)
  apply (separation_iff _ _).mpr
  refine .inr (.inr ⟨n,t/w.unit,h,?_,?_⟩)
  · intro z hz
    rw [le_div_iff₀ w.metric]
    have a := p _ (w.member i hz)
    simpa [dot2,mul_add,add_mul,mul_comm,mul_left_comm,mul_assoc] using a
  intro z hz
  rw [div_le_iff₀ w.metric]
  have a := q _ (w.member j hz)
  simpa [dot2,mul_add,add_mul,mul_comm,mul_left_comm,mul_assoc] using a

include w in
theorem extract [Fintype F] {root : F}
    (small : D.Small l) (arity : ∀ i, (D.corners i).length ≤ b)
    (conn : ∀ i, ReflTransGen D.adj root i) (length : D.limit b l ≤ m+3)
    (paper : A.Paper C) : ∃ N, D.rigid N := by
  obtain ⟨g,h⟩ := paper
  choose X fit using fun i => (w.piece i).orient h
  apply Board.close small arity conn length (w.layout h fit)
  intro p hp
  simp only [motion,convert_matrix]
  exact (w.joints p hp).close h (fit p.1) (fit p.2)

end Mount
end VertexDecision.Universal

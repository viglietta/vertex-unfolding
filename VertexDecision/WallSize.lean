import VertexDecision.WallReady
import VertexDecision.TopBounds

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
open Separation

def box (B : ℝ) := {x : V2 | |x.1| < B ∧ |x.2| < B}

def cube (B : ℝ) (x : V3) := xy x ∈ box B ∧ |x.2.2| < B

variable {B : ℝ}

theorem box_convex : Convex ℝ (box B) := by
  have f (x y : ℝ) (a b : ℝ) (hx : |x| < B) (hy : |y| < B)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) : |a*x + b*y| < B := by
    rw [abs_lt] at hx hy ⊢
    rcases ha.eq_or_lt with z | z
    · rw [← z,zero_add] at e
      simpa [← z,e] using hy
    constructor <;> nlinarith [mul_lt_mul_of_pos_left hx.1 z,mul_lt_mul_of_pos_left hx.2 z,
      mul_le_mul_of_nonneg_left hy.1.le hb,mul_le_mul_of_nonneg_left hy.2.le hb,
      congrArg (fun c => c * B) e]
  intro x hx y hy a b p q e
  exact ⟨f _ _ _ _ hx.1 hy.1 p q e,f _ _ _ _ hx.2 hy.2 p q e⟩

theorem cube_distance {x y : V3} (p : cube B x) (q : cube B y) :
    sq3 (x-y) ≤ (4*B)^2 := by
  have f {x y : ℝ} (a : |x| < B) (b : |y| < B) : (x-y)*(x-y) ≤ 4*B^2 := by
    have t := abs_sub x y
    have l : |x-y| ≤ 2*B := by linarith
    nlinarith [sq_abs (x-y),abs_nonneg (x-y)]
  have m : (x.1-y.1)*(x.1-y.1) ≤ 4*B^2 := f p.1.1 q.1.1
  have n : (x.2.1-y.2.1)*(x.2.1-y.2.1) ≤ 4*B^2 := f p.1.2 q.1.2
  have l := f p.2 q.2
  simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub]
  nlinarith

def Range (A : Pins U K R) (X : A.Bottom → V2) (pos : A.Bottom → V3) (H B : ℝ) :=
  |H|+1 < B ∧ ∀ b, X b ∈ box (B-4) ∧ cube B (pos b)

theorem range_exists (X : A.Bottom → V2) (pos : A.Bottom → V3) (H : ℝ) :
    ∃ B, Range A X pos H B := by
  have t : ∀ᶠ B : ℝ in atTop, Range A X pos H B := by
    refine (eventually_gt_atTop (|H|+1)).and (eventually_all.mpr fun b => ?_)
    filter_upwards [eventually_gt_atTop (|(X b).1|+4),eventually_gt_atTop (|(X b).2|+4),
      eventually_gt_atTop (|(pos b).1|),eventually_gt_atTop (|(pos b).2.1|),
      eventually_gt_atTop (|(pos b).2.2|)] with B q w e m n
    exact ⟨⟨by linarith,by linarith⟩,⟨e,m⟩,n⟩
  exact t.exists

omit [Fintype R] in
theorem Range.positive {H : ℝ} {x : A.Bottom → V2} {p : A.Bottom → V3}
    (k : Range A x p H B) : 0 < B := by linarith [k.1,abs_nonneg H]

theorem Range.varies {H : ℝ} (k : Range A (X 0) (pos 0) H B)
    (f : A.UprightFamily X pos δ w) : ∀ᶠ d : ℝ in 𝓝 0, Range A (X d) (pos d) H B := by
  refine (Eventually.of_forall (fun _ => k.1)).and (eventually_all.mpr fun b => ?_)
  obtain ⟨⟨a,c⟩,⟨m,l⟩,u⟩ := k.2 b
  have i := f.chart b
  have j := f.spatial b
  exact ((i.fst.abs.eventually (gt_mem_nhds a)).and (i.snd.abs.eventually (gt_mem_nhds c))).and
    (((j.fst.abs.eventually (gt_mem_nhds m)).and (j.snd.fst.abs.eventually (gt_mem_nhds l))).and
    (j.snd.snd.abs.eventually (gt_mem_nhds u)))

theorem unit_box {x y : V2} (p : y ∈ box (B-4)) (e : 0 < ε) (l : ε ≤ 1/16)
    (m : sq2 (x-y) < ε^2) : x ∈ box (B-3) := by
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at m
  have a : |x.1-y.1| < 1 := by
    nlinarith [sq_abs (x.1-y.1),_root_.sq_nonneg (x.2-y.2)]
  have b : |x.2-y.2| < 1 := by
    nlinarith [sq_abs (x.2-y.2),_root_.sq_nonneg (x.1-y.1)]
  exact ⟨by linarith [p.1,abs_sub_abs_le_abs_sub x.1 y.1],
    by linarith [p.2,abs_sub_abs_le_abs_sub x.2 y.2]⟩

theorem stretch_box {x : V2} (m : x ∈ box B) (p : 0 < d) (k : d ≤ 1) (H : ℝ) :
    xy (realize d H x) ∈ box B := by
  refine ⟨m.1,?_⟩
  change |d*x.2| < _
  rw [abs_mul,abs_of_pos p]
  exact (mul_le_of_le_one_left (abs_nonneg _) k).trans_lt m.2

theorem post_box {C : Frame} {α : ℝ} (s : WallLine.Safe C d α h r ε) (l : h ≤ 1)
    (u : C.p ∈ box (B-3)) (v : C.q ∈ box (B-3)) (b i : Bool) :
    xy (C.position d (slotPoint b i α h r)) ∈ box B := by
  let t := tick b i α h
  obtain ⟨tp,tq⟩ := s.small.inner b i
  have k : (1-t) • C.p + t • C.q ∈ box (B-3) :=
    box_convex u v (sub_nonneg.mpr tq.le) tp.le (sub_add_cancel _ _)
  have eq : (1-t) • C.p + t • C.q = C.p + t • C.span := by
    rw [Frame.span,smul_sub,sub_smul,one_smul]
    abel
  rw [eq] at k
  obtain ⟨p,q⟩ := bulge_size s.small.weak s.small.mild tp tq
  have high : |-h*bulge r t| ≤ 2 := by
    rw [abs_mul,abs_neg,abs_of_pos s.small.rise,abs_of_pos (by linarith : 0 < bulge r t)]
    nlinarith [s.small.rise]
  have m := s.speed
  unfold sq2 dot2 at m
  have f {x y z : ℝ} (w : |x| < B-3) (r' : y*y+z*z < ε^2) :
      |x+(-h*bulge r t)*y| < B := by
    have a : |y| ≤ 1 := by nlinarith [s.pos,s.near,sq_abs y,_root_.sq_nonneg z]
    have q := mul_le_mul high a (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    rw [← abs_mul] at q
    exact (abs_add_le _ _).trans_lt (by linarith)
  exact stretch_box ⟨f k.1 m,f k.2 (by rw [add_comm]; exact m)⟩ s.hd s.nd _

set_option synthInstance.maxSize 16384

abbrev Apex (A : Pins U K R) := Corner (Belt R) A.Tile A.WallIndex → V3

structure Attached (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (h r d : ℝ) (v : Apex A) : Prop where
  low : ∀ i, v (.inl i) = realize (δ d) D.H (D.low X pos d i)
  post : ∀ b p (i : Bool), v (Cap.S b p (if i then 2 else 0)) =
    D.post X pos δ h r d (host A.plates.special b p) b i

variable {v : Apex A} {T : A.Tile} {sel : Nonroot T → Fin 3}
variable {order : Ordinary A.WallIndex sel → Bool} {C : Cladding A.WallIndex sel}
variable {u : Side A.Tile → V2} {N : Bool × A.WallIndex → V2} {Z : ℝ}

def assign (pos : A.Bottom → V3) (v : Apex A) (C : Cladding A.WallIndex sel) :=
  Sum.elim (topPos v C) pos

theorem Attached.bounded (m : D.Attached X pos δ h r d v)
    (z : Levels v C D.H Z)
    (deck : A.plan.Decked A.plates.special sel order v C)
    (o : A.plan.Overlay A.plates.special (D.low X pos d) u (D.lifted X pos h r d) N (δ d) v)
    (a : D.Aligned X pos ε d) (s : ∀ j,
      WallLine.Safe (D.frame X pos d j) (δ d) (D.rate j) h r ε)
    (l : h ≤ 1) (t : Range A (X d) (pos d) D.H B) :
    ∀ x, cube B (assign (pos d) v C x) := by
  have p := s none
  have base (j) : D.low X pos d j ∈ box (B-3) :=
    unit_box (t.2 _).1 p.pos p.near (a.neat.near j)
  have px (i) : xy (v (.inl i)) ∈ box B := by
    rw [m.low]
    obtain ⟨a,b⟩ := base i
    exact stretch_box ⟨by linarith,by linarith⟩ p.hd p.nd _
  have py (b q) (i : Bool) : xy (v (Cap.S b q (if i then 2 else 0))) ∈ box B := by
    rw [m.post]
    exact post_box (s _) l (base _) (base _) b i
  rintro (x|x)
  · refine ⟨deck.within o box_convex px py x,?_⟩
    change |(topPos v C x).2.2| < B
    rw [abs_lt]
    have lb := (deck.above_base z x).1
    have ub := deck.below_cap z x
    constructor <;> linarith [t.1,le_abs_self D.H,neg_le_abs D.H]
  · exact (t.2 _).2

end VertexDecision.Cap.Pins.Parameters

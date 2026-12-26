import VertexDecision.PatchSolid
import VertexDecision.DiskRational

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections DiskSection

variable {K : Subfield ℝ} {a b c : V3}

theorem mix_over {d : ℝ} (qa : Over K a) (qb : Over K b) (qd : d ∈ K) :
    Over K (mix a b d) := by
  have coord {x y : ℝ} (u : x ∈ K) (v : y ∈ K) :
      (1-d)*x+d*y ∈ K :=
    K.add_mem (K.mul_mem (K.sub_mem K.one_mem qd) u) (K.mul_mem qd v)
  exact ⟨coord qa.1 qb.1,coord qa.2.1 qb.2.1,coord qa.2.2 qb.2.2⟩

theorem plane_over (qa : Over K a) (qb : Over K b) (qc : Over K c) :
    let t := plane a b c
    t.a ∈ K ∧ t.b ∈ K ∧ t.c ∈ K ∧ t.d ∈ K := by
  have prod {x y z u v w : ℝ} (p : x ∈ K) (q : y ∈ K) (r : z ∈ K)
      (h : u ∈ K) (j : v ∈ K) (k : w ∈ K) :
      (x-y)*(z-u)-(v-u)*(w-y) ∈ K :=
    K.sub_mem (K.mul_mem (K.sub_mem p q) (K.sub_mem r h))
      (K.mul_mem (K.sub_mem j h) (K.sub_mem k q))
  have x : (plane a b c).a ∈ K := prod qb.2.1 qa.2.1 qc.2.2 qa.2.2 qb.2.2 qc.2.1
  have y : (plane a b c).b ∈ K := prod qb.2.2 qa.2.2 qc.1 qa.1 qb.1 qc.2.2
  have z : (plane a b c).c ∈ K := prod qb.1 qa.1 qc.2.1 qa.2.1 qb.2.1 qc.1
  exact ⟨x,y,z,K.neg_mem (K.add_mem (K.add_mem (K.mul_mem x qa.1)
    (K.mul_mem y qa.2.1)) (K.mul_mem z qa.2.2))⟩

theorem above_over (qa : Over K a) (qb : Over K b) (qc : Over K c)
    {p : V2} (qp : Cell.Defined K p) {z : ℝ} (qz : z ∈ K) :
    Over K (above a b c p z) := by
  obtain ⟨x,y,u,v⟩ := plane_over qa qb qc
  have q : (plane a b c).atPt (p.1,p.2,0) ∈ K :=
    K.add_mem (K.add_mem (K.add_mem (K.mul_mem x qp.1) (K.mul_mem y qp.2))
      (K.mul_mem u K.zero_mem)) v
  exact ⟨qp.1,qp.2,K.sub_mem qz (K.div_mem q u)⟩

structure Cuts.Exact (K : Subfield ℝ) (t : Cuts) : Prop where
  u : t.u.val ∈ K
  v : t.v.val ∈ K
  w : t.w.val ∈ K
  x : t.x.val ∈ K
  y : t.y.val ∈ K
  z : t.z.val ∈ K

structure Frame.Exact (K : Subfield ℝ) (f : Frame) : Prop where
  A : Over K f.A
  B : Over K f.B
  C : Over K f.C
  D : Over K f.D

namespace Frame

variable {t : Cuts} {f : Frame} {r : Rates}

theorem Exact.raw (q : f.Exact K) (k : t.Exact K) (i : Knot) :
    Over K (f.raw t i) := by
  have u := mix_over q.D q.A k.u
  have v := mix_over q.D q.B k.v
  have w := mix_over q.D q.C k.w
  rcases i with a|b
  · rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) a with rfl|rfl|rfl
    · exact q.A
    · exact q.B
    · exact q.C
  rcases (by decide : ∀ i : Row, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) b with
    rfl|rfl|rfl|rfl|rfl
  · exact mix_over w u k.x
  · exact u
  · exact mix_over w q.C k.z
  · exact v
  · exact mix_over w v k.y

theorem Exact.tip (q : f.Exact K) (k : t.Exact K) (w : ∀ m i, r m i ∈ K)
    {d : ℝ} (s : d ∈ K) (x : Socket) : Over K (f.tip t r d x) := by
  rcases x with j|⟨m,i⟩
  · exact q.raw k (.inl j)
  exact mix_over (q.raw k (.inr m)) (q.raw k (ray m i)) (K.mul_mem (w m i) s)

theorem Exact.construct (q : f.Exact K) (k : t.Exact K) (w : ∀ m i, r m i ∈ K)
    (pos : ∀ m i, 0 < r m i) :
    ∃ d : ℝ, 0 < d ∧ d ∈ K ∧ (∀ x, Over K (f.tip t r d x)) ∧
      Certified (f.tip t r d) := by
  obtain ⟨d,hd,dk,test⟩ := f.certified_rational t K pos
  exact ⟨d,hd,dk,q.tip k w dk,test⟩

end Frame

theorem lift_patch (qa : Over K a) (qb : Over K b) (qc : Over K c)
    (tri : Cell.turn (Separation.xy a) (Separation.xy b) (Separation.xy c) ≠ 0)
    {p : V2} (qp : Cell.Defined K p) {z : ℝ} (qz : z ∈ K) (up : 0 < z)
    {t : Cuts} (k : t.Exact K) {r : Rates} (w : ∀ m i, r m i ∈ K) (pos : ∀ m i, 0 < r m i) :
    let f : Frame := ⟨a,b,c,above a b c p z,above_off tri p up⟩
    ∃ d : ℝ, 0 < d ∧ d ∈ K ∧ (∀ x, Over K (f.tip t r d x)) ∧
      Certified (f.tip t r d) := by
  exact Frame.Exact.construct ⟨qa,qb,qc,above_over qa qb qc qp qz⟩ k w pos

end VertexDecision.Cap.Patch

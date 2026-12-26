import VertexDecision.DiskStrictCap
import VertexDecision.OrientedMount
import VertexDecision.StripBuildSchedule

noncomputable section
namespace VertexDecision.DiskStrict
open Flare Branches DiskArms

variable {O P Q W : V3} {M t : ℝ}

theorem ray_size (r : Ray M t O P) (big : 10000 ≤ M) (tp : 0 < t) :
    |P.1-O.1| ≤ 6*M*t ∧ |P.2.1-O.2.1| ≤ M*t ∧ |P.2.2-O.2.2| ≤ M*t := by
  obtain ⟨x,y,z,u⟩ := r.box big tp
  simp only [scale,Prod.fst_sub,Prod.snd_sub] at x y z u
  have wide := mul_le_mul_of_nonneg_right big tp.le
  exact ⟨x,by linarith only [wide,y,tp],abs_le.mpr
    ⟨by linarith only [z,wide,tp],by linarith only [u,wide,tp]⟩⟩

theorem ray_base (r : Ray M t O P) (s : Ray M t O Q) (big : 10000 ≤ M) (tp : 0 < t) :
    sq3 (Q-P) < (14*M*t)^2 := by
  obtain ⟨x,y,z⟩ := ray_size r big tp
  obtain ⟨u,v,w⟩ := ray_size s big tp
  have diff {a b c k : ℝ} (l : |a-c| ≤ k) (m : |b-c| ≤ k) :
      (b-a)^2 ≤ (2*k)^2 := by
    have f : |b-a| ≤ 2*k := by linarith only [l,m,abs_sub_le b c a,abs_sub_comm c a]
    exact sq_le_sq' (abs_le.mp f).1 (abs_le.mp f).2
  have mp : 0 < M := by linarith only [big]
  simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub]
  linarith only [diff x u,diff y v,diff z w,sq_pos_of_pos (mul_pos mp tp)]

theorem high_tip (r : Ray M t O P) (big : 10000 ≤ M) (tp : 0 < t)
    (tall : Tall O W (1000*M*t)) :
    HighTip (W-P) ∧ 800*M*t < (W-P).2.2 := by
  obtain ⟨x,y,z⟩ := ray_size r big tp
  have mp : 0 < M := by linarith only [big]
  have prod := mul_pos mp tp
  have dz : 800*M*t < W.2.2-P.2.2 := by
    linarith only [tall.height,(abs_le.mp z).2,prod]
  refine ⟨⟨?_,?_,?_⟩,dz⟩
  · exact lt_trans (by positivity : 0 < 800*M*t) dz
  · change 10*|W.1-P.1| ≤ W.2.2-P.2.2
    linarith only [abs_sub_le W.1 O.1 P.1,abs_sub_comm O.1 P.1,x,tall.longitudinal,dz,prod]
  · change |W.2.1-P.2.1| ≤ 3*(W.2.2-P.2.2)
    linarith only [abs_sub_le W.2.1 O.2.1 P.2.1,abs_sub_comm O.2.1 P.2.1,y,tall.transverse,dz,prod]

theorem tall_join {A B C : V3} (left : LongEdge (B-A)) (right : LongEdge (C-B))
    (r : Ray M t O B) (s : Ray M t O C) (big : 10000 ≤ M) (tp : 0 < t)
    (tall : Tall O W (1000*M*t)) (p : V2) :
    ∃ (h : ℝ) (u v : V2), 500*M*t < h ∧ sq3 (W-B) = 2*h^2 ∧
      Join A B C W p (diagonal p h) (diagonal p (2*h)) u v := by
  obtain ⟨high,lo⟩ := high_tip r big tp tall
  have mp : 0 < M := by linarith only [big]
  have sq := (sq_lt_sq₀ (by positivity) high.height.le).mpr lo
  have len := ray_base r s big tp
  have lift := sq.trans_le (sq3_z _)
  have large : 2*sq3 (C-B) < sq3 (W-B) := by
    linarith only [len,lift,sq_nonneg (M*t)]
  obtain ⟨h,u,v,hp,eq,x⟩ := DiskStrict.join left.reverse right high large p
  exact ⟨h,u,v,(sq_lt_sq₀ (by positivity) hp.le).mp
    (by linarith only [eq,lift,sq_nonneg (M*t)]),eq,x⟩

end VertexDecision.DiskStrict

namespace VertexDecision.DiskSection
open Flare DiskStrict

def Batch.paired {D : Type} (b : Batch D) (M : ℝ) (d : D) (i : Index) (p : V2) :=
    ∃ (h : ℝ) (u v : V2), 500*M*b.t d < h ∧ sq3 (b.W d-b.high d i) = 2*h^2 ∧
      DiskStrict.Join (b.low d i) (b.high d i) (b.high d (next i)) (b.W d) p
        (diagonal p h) (diagonal p (2*h)) u v

end VertexDecision.DiskSection

namespace VertexDecision.DiskSection.Batch.Valid
open Flare Branches DiskArms DiskStrict

variable {F D : Type} {M q B : ℝ} {walls : F → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ} {b : Batch D}

theorem strict_pair (valid : b.Valid M q walls rim rank) (frame : Frames walls rim)
    (bp : 0 < B) (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    (d : D) (far : 2*M*B ≤ b.t d)
    (tip : ∃ j : Fin 29, b.W d = (b.chart d).candidate q (1000*M*b.t d) j)
    (i : Index) (p : V2) :
    ∃ (h : ℝ) (u v : V2), 500*M*b.t d < h ∧ sq3 (b.W d-b.high d i) = 2*h^2 ∧
      DiskStrict.Join (b.low d i) (b.high d i) (b.high d (next i)) (b.W d) p
        (diagonal p h) (diagonal p (2*h)) u v := by
  have u := valid.ready d
  have g := valid.positive d
  obtain ⟨_,_,a⟩ := valid.full_panel frame bp small far i 0
  obtain ⟨_,_,c⟩ := valid.full_panel frame bp small far (next i) 0
  have ray (k) : Ray M (b.t d) (b.chart d).O (b.low d k) := by
    have eq : rim d (b.sort d 0) = (b.chart d).O := by
      change (rim d ∘ b.sort d) 0 = _
      rw [← u.exact]
      simp [Chart.anchor,Chart.world]
    have h := valid.broad frame bp small far k (b.sort d 0)
    rw [eq] at h
    exact ⟨_,_,h,by rw [← u.scale]; exact u.valid.speed k,rfl⟩
  have tall : Tall (b.chart d).O (b.W d) (1000*M*b.t d) := by
    obtain ⟨j,e⟩ := tip
    rw [e]
    have m : 0 < M := by linarith only [valid.space.big]
    exact u.valid.tall (by positivity) j
  exact tall_join a.long c.long (ray (next i)) (ray (next (next i))) valid.space.big g tall p

end VertexDecision.DiskSection.Batch.Valid

namespace VertexDecision.Cap.Pins.StripCore
open Flare DiskSection Outline DiskStrict
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {c : A.StripCore} {b : Batch (UnitDisk A.WallIndex c.sel)} {B : ℝ}

private theorem height_limit {m l x y : ℝ} (high : 10000 ≤ m)
    (pos : 0 < l) (le : l ≤ x) (low : 4*m*x ≤ y) : 2*m*l ≤ y := by
  have mp : 0 < m := by linarith only [high]
  linarith only [low,mul_le_mul_of_nonneg_left le mp.le,mul_pos mp pos]

private theorem diameter_info {U E D : Type} {u : Fintype U} {e : Fintype E}
    {M δ : ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {s : E}
    (a : @Shell.Clear U E D u e M δ walls rim s) :
    0 < δ ∧ (∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ δ^2) :=
  ⟨a.positive,a.small⟩

theorem fixedTips.strict_pair (tips : c.fixedTips b b.t)
    (d : UnitDisk A.WallIndex c.sel) (far : 2*c.M*(4*c.L) ≤ b.t d)
    (i : Index) (p : V2) : b.paired c.M d i p := by
  exact tips.1.strict_pair c.ready.core.frame (diameter_info c.ready.clear).1 (diameter_info c.ready.clear).2 d far
    (tips.2.2 d) i p

theorem Scheduled.scale (s : c.Scheduled B b)
    (d : UnitDisk A.WallIndex c.sel) : 4*c.M*B ≤ b.t d := by
  obtain ⟨_,seats,drop,_⟩ := s
  exact drop.large d

theorem Scheduled.strict_pair (s : c.Scheduled B b) (large : 4*c.L ≤ B)
    (d : UnitDisk A.WallIndex c.sel) (i : Index) (p : V2) : b.paired c.M d i p :=
  s.1.strict_pair d (height_limit c.ready.space.big (diameter_info c.ready.clear).1 large (s.scale d)) i p

end
end VertexDecision.Cap.Pins.StripCore

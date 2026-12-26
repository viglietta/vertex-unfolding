import VertexDecision.UniversalSweepRealize

noncomputable section
namespace VertexDecision.Universal.Travel
open Flare Tilt Decor Fabric
open scoped Classical
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option Elab.async false

def Broad {xs : List V2} (p : Profile xs) (v : V2) :=
  6/25 ≤ p.width ∧ p.limit v ≤ 6/25

theorem Broad.join {xs ys : List V2} {p : Profile xs} {q : Profile ys} {x y : V2}
    (a : Broad p x) (b : Broad q y) :
    p.limit x ≤ q.width ∧ q.limit y ≤ p.width :=
  ⟨a.2.trans b.1,b.2.trans a.1⟩

variable {u : ℤ} {xs : List XY} {L : ℚ} {v : XY}

theorem cost (big : (40000:ℚ) ≤ L) :
    factor L * 2 ≤ Stock.RowAxis.width L ∧ Stock.RowAxis.width L ≤ 6/25 ∧
      6/25 ≤ clearance L := by
  have k : (40000:ℝ) ≤ L := by exact_mod_cast big
  have g := factor_pos k
  refine ⟨mul_le_mul_of_nonneg_left (by norm_num) g.le,?_,(Film.width k).le⟩
  have h : 0 < (L:ℝ) := by linarith
  rw [Stock.RowAxis.width,factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

namespace Rail
variable (d : Packet u xs) (b : Bool) (big : 40000 ≤ L)

def profile (d : Packet u xs) (b : Bool) (big : 40000 ≤ L) : Profile (d.points b L) where
  width := clearance L
  limit := Film.nearby d.edge b L
  own := fun x _ => (Film.limit d.edge b big x).2
  choice := ⟨_,Film.prototype d.edge b true big⟩

theorem meet (h : 0 < u) (e : v ∈ xs.take 2) :
    Broad (profile d b big) (d.old v) ∧ (profile d b big).can (d.old v) := by
  rw [d.corner b big h e]
  refine ⟨⟨(cost big).2.2,?_⟩,_,Film.prototype d.edge b (d.far v) big,?_⟩
  · exact (Film.endpoint d.edge b big _).le.trans ((cost big).1.trans (cost big).2.1)
  exact fun _ hx ne => Film.ahead d.edge b _ big hx ne

theorem side (x : XY) (j : Bool) :
    (profile d b big).limit (d.side b L x j) ≤ Stock.RowAxis.width L ∧
    Stock.RowAxis.width L ≤ (profile d b big).width :=
  ⟨(Film.endpoint d.edge b big _).le.trans (cost big).1,(cost big).2.1.trans (cost big).2.2⟩

end Rail
end VertexDecision.Universal.Travel

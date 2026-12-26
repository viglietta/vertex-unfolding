import VertexDecision.UniversalReadReceiver

noncomputable section
namespace VertexDecision.Ten.World
open Flare Branches Cap Connector

variable {U K R : Type} {A : Pins U K R} {C g : R → V2} {k : ℝ}
  {X Y : Pose} {m : ℕ} {L : ℝ} {low top : Plate A C k}

structure Joint (low top : Plate A C k) (m : ℕ) (L : ℝ) where
  big : 40000 ≤ L
  bond : low.Bond top 0
  distinct : low.id ≠ top.id
  mouth : Mouth low.face top.face L
  left : ℕ → Plate A C k
  right : ℕ → Plate A C k
  first : Chain left m L (long L)
  second : Chain right m L (short L)
  firstChart : Same low (left (m+3)) false (2*L) (long L)
  secondChart : Same low (right (m+3)) true L (short L)
  firstRemote : top.id ≠ (left (m+2)).id
  secondRemote : top.id ≠ (right (m+2)).id
  firstCorner : stop ∈ (left (m+2)).face
  secondCorner : stop ∈ (right (m+2)).face
  direct : Test top.face false L (2*L) (17/20/L) (-9/20)
  reverse : Test top.face true L (2*L) (11/20/L) 0
  shortFace : ∀ j, Test top.face j L L (11/20/L) 0

namespace Joint

theorem read (d : Joint low top m L) (paper : A.Copy C g)
    (lo : low.Fits g X) (hi : top.Fits g Y) : Coupled m (matrix X) (matrix Y) := by
  obtain ⟨P,a,p,u,l⟩ := d.first.read paper
  obtain ⟨Q,b,q,v,r⟩ := d.second.read paper
  obtain ⟨f,t,rel⟩ := aligned (d.bond.matching paper lo hi).symm
  have bound : 10000 ≤ L := by linarith only [d.big]
  have sep := Plate.clear d.first.positive paper d.distinct lo hi
  have s := Plate.clear d.first.positive paper d.firstRemote hi (p (m+2))
  have z := Plate.clear d.second.positive paper d.secondRemote hi (q (m+2))
  have near := rel.main d.mouth sep
  obtain ⟨_,_,_,dir,rev,small⟩ := design d.big
  refine ⟨matrix_unit X,a,b,_,_,_,_,L,long L,short L,f,t,bound,u,v,
    ⟨near,?_,?_⟩,rel.mat⟩
  · cases f
    · exact rel.outside (j:=false) d.direct s d.firstCorner
        (last_corner d.firstChart lo (p _) (l (m+2) le_rfl) (by linarith only [dir]))
    exact rel.outside (j:=false) d.reverse s d.firstCorner
      (last_corner d.firstChart lo (p _) (l (m+2) le_rfl) rev)
  exact rel.outside (j:=true) (d.shortFace _) z d.secondCorner
    (last_corner d.secondChart lo (q _) (r (m+2) le_rfl)
      (show (L+2)*(11/20/L)+0 = 12/5-(L+2)*short L by rw [add_zero,small]))

theorem precision (d : Joint low top m L) (paper : A.Copy C g) :
    ∃ X Y, low.Fits g X ∧ top.Fits g Y ∧
      ∀ i j, 9 * |matrix Y i j - matrix X i j| < RealSystem.Distance.accuracy (m+3) := by
  obtain ⟨X,x⟩ := low.orient paper
  obtain ⟨Y,y⟩ := top.orient paper
  exact ⟨X,Y,x,y,(d.read paper x y).close⟩

end Joint
end VertexDecision.Ten.World

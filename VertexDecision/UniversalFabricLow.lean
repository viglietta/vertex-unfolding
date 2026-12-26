import VertexDecision.UniversalFabricWeave
import VertexDecision.UniversalFabricSlim

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

open Tilt

variable {L : ℚ} {u : ℤ} {xs : List XY} {U K R : Type} {A : Pins U K R} {C : R → V2}
    {k : ℝ} {P Q : Plate A C k} {x : XY} {m : ℕ}

theorem reduced (big : (40000:ℚ) ≤ L) : 0 < factor L :=
  factor_pos (by exact_mod_cast big)

namespace Packet

variable (d : Packet u xs) (flip : Bool)

def axes (d : Packet u xs) (flip : Bool) (x : XY) := view d.edge flip (d.far x)

include flip in
theorem port_eq (hu : 0 < u) (big : (40000:ℚ) ≤ L) (h : x ∈ xs.take 2) :
    d.old x = center d.p d.q (offset d.p d.q) (d.far x) := by
  rw [d.corner flip big hu h,center_main d.edge _ _ big]

theorem row_eq (hu : 0 < u) (big : (40000:ℚ) ≤ L) (h : x ∈ xs.take 2) (j : Bool) :
    d.side flip L x j =
      embed (d.axes flip x) (d.old x) (factor L) (real2 (Stock.sidePin L j)) := by
  rw [d.port_eq flip hu big h]
  exact row d.edge flip (d.far x) j big

theorem full (hu : 0 < u) (big : (40000:ℚ) ≤ L) (h : x ∈ xs.take 2) (i : Fin 10) :
    embed (d.axes flip x) (d.old x) (factor L) (real2 (Stock.base L i)) ∈
      Lock.Plate.corners (d.points flip L) := by
  rw [d.port_eq flip hu big h,Stock.base_real,points,coords d.edge flip big]
  exact ⟨_,(shift d.edge flip (d.far x) (by exact_mod_cast big : (40000:ℝ) ≤ L) i).symm⟩

theorem lower (hu : 0 < u) (big : (40000:ℚ) ≤ L) (h : x ∈ xs.take 2)
    (r : P.corners = Lock.Plate.corners (d.points flip L)) (z : d.old x ∈ P.corners) :
    Stock.lower (recenter P (d.axes flip x) z (reduced big)) L := by
  rintro _ ⟨_,hw,rfl⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  change embed _ _ _ _ ∈ P.corners
  rw [r]
  exact d.full flip hu big h i

theorem on_lower (hu : 0 < u) (big : (40000:ℚ) ≤ L) (h : x ∈ xs.take 2)
    (z : d.old x ∈ P.corners) (j : Bool) :
    (recenter P (d.axes flip x) z (reduced big)).loc (real2 (Stock.sidePin L j)) =
      P.loc (d.side flip L x j) := by
  rw [d.row_eq flip hu big h]
  rfl

end Packet

def splice {T : Pose} {o w : V2} (big : (40000:ℚ) ≤ L) (pos : 0 < k)
    (ho : o ∈ P.corners) (hw : w ∈ Q.corners) (ne : P.id ≠ Q.id) (join : Tie P Q o w)
    (lo : Stock.lower (recenter P T ho (reduced big)) L)
    (hi : Receiver (recenter Q T hw (reduced big)).face L)
    (rows : ∀ j, Stock.Row (recenter P T ho (reduced big)) (recenter Q T hw (reduced big)) L m j) :
    Splice P Q m := by
  let a := recenter P T ho (reduced big)
  let b := recenter Q T hw (reduced big)
  have r : (40000:ℝ) ≤ L := by exact_mod_cast big
  have c : ∀ i, plate L (long L) (short L) i ∈ a.face := by
    intro i
    rw [← Stock.base_real]
    exact subset_convexHull ℝ _ (lo ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩)
  have h := div_pos pos (reduced big)
  let j := (rows false).data lo big
  let l := (rows true).data lo big
  have g := World.mouth r (convex_convexHull ℝ b.corners) c
    (subset_convexHull ℝ _ b.origin) hi.short
  exact ⟨_,L,factor L,T,o,w,a,b,chart _ _ _ _,chart _ _ _ _,
    ⟨r,(bond T ho hw (reduced big)).mpr join,ne,g,j.panels,l.panels,
      (j.chain r h).1,(l.chain r h).1,j.same,l.same,j.remote,l.remote,
      (j.chain r h).2,(l.chain r h).2,hi.long,hi.reverse,hi.short⟩⟩

end VertexDecision.Universal.Fabric


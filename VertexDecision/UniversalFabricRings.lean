import VertexDecision.UniversalFabricTines
import VertexDecision.UniversalFabricRim

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Tines
open Lock.Plate (StrictSide Perimeter Three)
variable {L : ℝ} {T : Pose}

def outline (T : Pose) (L : ℝ) :=
  let s := (List.finRange 10).map (point T L)
  if 0 < Lock.det T.u T.v then s else s.reverse

theorem size (T : Pose) (L : ℝ) : (outline T L).length = 10 := by
  simp only [outline]
  split <;> simp

theorem corners (T : Pose) (L : ℝ) : Lock.Plate.corners (outline T L) = shape T L := by
  ext x
  simp only [outline]
  split <;> simp [shape,Lock.Plate.corners]

theorem injective (T : Pose) (big : 40000 ≤ L) : Function.Injective (point T L) :=
  (unique (T:=T) (o:=0) (show (0:ℝ) < 1/10 by norm_num)).comp (Fork.inj (by linarith : 10000 ≤ L))

theorem broad (T : Pose) (L : ℝ) : ExceedsWidth (shape T L) (3/4) := by
  have w := Fork.width (L:=L) (S:=Set.range (Fork.tile L)) (fun i => Set.mem_range_self i)
  have he := width (show (0:ℝ) < 1/10 by norm_num) T 0 w
  rw [← Set.range_comp,show (1/10:ℝ)*(15/2) = 3/4 by norm_num] at he
  exact he

theorem strict (T : Pose) (big : 40000 ≤ L) (i j : Fin 10) (a : i ≠ j) (b : i+1 ≠ j) :
    (0 < Lock.det T.u T.v →
      0 < Lock.det (point T L (i+1)-point T L i) (point T L j-point T L i)) ∧
    (¬0 < Lock.det T.u T.v →
      0 < Lock.det (point T L i-point T L (i+1)) (point T L j-point T L (i+1))) := by
  have l : 0 < Lock.det (Fork.tile L (i+1)-Fork.tile L i) (Fork.tile L j-Fork.tile L i) :=
    Fork.ccw (by linarith) i j a b
  have k := area T 0 (1/10) (Fork.tile L (i+1)) (Fork.tile L j) (Fork.tile L i)
  constructor
  · intro h
    unfold point
    rw [k]
    exact mul_pos (mul_pos (by norm_num) h) l
  intro h
  have d : (Lock.det T.u T.v)^2 = 1 := by
    rw [show (Lock.det T.u T.v)^2 = sq2 T.u * sq2 T.v - (dot2 T.u T.v)^2 by
      simp [Lock.det,sq2,dot2]; ring,T.axes.first,T.axes.second,T.axes.perp]
    norm_num
  have neg : Lock.det T.u T.v < 0 := by nlinarith
  have g := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (show (0:ℝ) < (1/10)^2 by norm_num) neg) l
  rw [← k] at g
  unfold point
  simp only [Lock.det,Prod.fst_sub,Prod.snd_sub] at g ⊢
  linarith only [g]

theorem perimeter (T : Pose) (big : 40000 ≤ L) : Perimeter (outline T L) := by
  constructor
  · rw [corners]
    exact Lock.Plate.wide_three (broad T L) (by norm_num)
  rw [corners]
  simp only [outline]
  split
  next dir =>
    have s (i : Fin 10) : StrictSide (shape T L) (point T L i) (point T L (i+1)) := by
      rintro _ ⟨j,rfl⟩
      by_cases a : i = j
      · exact .inl (congrArg _ a.symm)
      by_cases b : i+1 = j
      · exact .inr (.inl (congrArg _ b.symm))
      exact .inr (.inr ((strict T big i j a b).1 dir))
    exact ⟨_,rfl,s 0,s 1,s 2,s 3,s 4,s 5,s 6,s 7,s 8,s 9,trivial⟩
  next dir =>
    have s (i : Fin 10) : StrictSide (shape T L) (point T L (i+1)) (point T L i) := by
      rintro _ ⟨j,rfl⟩
      by_cases a : i = j
      · exact .inr (.inl (congrArg _ a.symm))
      by_cases b : i+1 = j
      · exact .inl (congrArg _ b.symm)
      exact .inr (.inr ((strict T big i j a b).2 dir))
    exact ⟨_,rfl,s 8,s 7,s 6,s 5,s 4,s 3,s 2,s 1,s 0,s 9,trivial⟩

end Tines
end VertexDecision.Universal.Fabric


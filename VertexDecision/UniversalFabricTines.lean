import VertexDecision.UniversalFabricFork
import VertexDecision.TenForkAxis

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Tines

variable {L : ℝ} {S : Set V2} {T : Pose}

def point (T : Pose) (L : ℝ) (i : Fin 10) := embed T 0 (1/10) (Fork.tile L i)
def shape (T : Pose) (L : ℝ) := Set.range (point T L)
def base (T : Pose) (L : ℝ) := convexHull ℝ (shape T L)

theorem contains (T : Pose) (L : ℝ) (i : Fin 10) : point T L i ∈ base T L :=
  subset_convexHull ℝ _ (Set.mem_range_self _)

theorem central (big : 40000 ≤ L) (T : Pose) {x y : ℝ}
    (a : |x| ≤ 2) (b : |y| ≤ 2) :
    embed T 0 (1/10) (x,35/4+y) ∈ base T L := by
  let d := 35/4-99/80*(1/L)
  have h : 8 < d := by
    have v : 1/L ≤ 1/40000 := one_div_le_one_div_of_le (by norm_num) big
    unfold d
    linarith
  let S := {z | embed T 0 (1/10) z ∈ base T L}
  have cv : Convex ℝ S := pull (convex_convexHull _ _) _ _ _
  have r : (d,11) ∈ S := contains T L 6
  have l : (-d,11) ∈ S := by
    rw [show -d = -35/4+99/80*(1/L) by unfold d; ring]
    exact contains T L 7
  have c : ((0,0):V2) ∈ S := contains T L 2
  have u := abs_le.mp a
  have v := abs_le.mp b
  have w := mul_lt_mul_of_pos_right h (show 0 < 35/4+y by linarith only [v.1])
  have g := mul_pos (show 0 < d by linarith) (show 0 < 11-(35/4+y) by linarith only [v.2])
  exact Shape.triangle (z:=(x,35/4+y)) cv c r l
    (by norm_num [Plane.det]; linarith only [u.1,v.1,w])
    (by norm_num [Plane.det]; linarith only [u.2,v.1,w])
    (by norm_num [Plane.det]; linarith only [g])

def frame (T : Pose) (side : Bool) : Pose :=
  ⟨0,T.v,hand (!side) T.u,by
    have h := T.axes
    have a := h.first
    have b := h.perp
    simp only [sq2,dot2] at a b
    cases side <;> constructor
    all_goals first | exact h.second | exact h.first |
      simp [hand,sq2,dot2]; linarith only [a,b]⟩

def pin : Option Bool → Fin 10
  | none => 2
  | some false => 5
  | some true => 8

def transform (T : Pose) (port : Option Bool) := port.elim T (frame T)

theorem put (big : 40000 ≤ L) (T : Pose) {z : V2} (hz : z ∈ convexHull ℝ (Opening.fork L)) :
    embed T 0 (factor L) z ∈ base T L := by
  have p : 0 < L := by linarith
  have cv := pull (convex_convexHull ℝ (shape T L)) T 0 (factor L)
  apply convexHull_min (s:=Opening.fork L) _ cv hz
  rintro _ ⟨i,rfl⟩
  have a := contains T L i
  change embed T 0 (factor L) (L • Fork.tile L i) ∈ base T L
  convert a using 1
  ext <;> simp [embed,factor,Lock.place,point] <;> field_simp

theorem branch (big : 40000 ≤ L) (T : Pose) (side : Bool) (z : V2) :
    embed (frame T side) (point T L (pin (some side))) (factor L) z =
      embed T 0 (factor L) (child side L z) := by
  have p : 0 < L := by linarith
  cases side <;> ext <;> simp [embed,point,pin,frame,hand,Fork.tile,Fork.vertex,
    Lock.place,child,Narrow.signX,factor] <;> field_simp <;> ring

theorem accepts (big : 40000 ≤ L) (T : Pose) (port : Option Bool) :
    Slim ((embed (transform T port) (point T L (pin port)) (factor L)) ⁻¹' base T L) L := by
  have map {S R : Set V2} (a : Slim S L) (f : S ⊆ R) : Slim R L :=
    ⟨f a.left,f a.knee,f a.zero,f a.right,f a.high⟩
  cases port with
  | none =>
    apply map (fork_all big).1
    intro z hz
    have e : point T L (pin none) = 0 := by
      simp [point,pin,embed,Fork.tile,Fork.vertex,Lock.place]
    rw [Set.mem_preimage,e]
    exact put big T hz
  | some side =>
    apply map (child_slim big side)
    intro z hz
    change embed (frame T side) (point T L (pin (some side))) (factor L) z ∈ base T L
    rw [branch big]
    exact put big T hz

end Tines
end VertexDecision.Universal.Fabric


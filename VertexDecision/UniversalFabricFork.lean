import VertexDecision.UniversalFabricSlim
import VertexDecision.UniversalFabricBase
import VertexDecision.UniversalOpenFork

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

open Opening (fork)
open Narrow (signX)

variable {L : ℝ} {S : Set V2}

theorem slim_extend (cv : Convex ℝ S) (p : 0 < L) {x : ℝ}
    (lo : x < -9/4*L) (left : (x,-(9/20) - 17/20/L*x) ∈ S)
    (knee : (-3/2*L,33/40) ∈ S) (base : (0:V2) ∈ S) (right : (9/4*L,99/80) ∈ S)
    (top : (0,2*L) ∈ S) : Slim S L := by
  refine ⟨?_,knee,base,right,top⟩
  apply Opening.line_segment cv (u:=17/20/L) (v:=-(9/20)) left knee lo
  · change -9/4*L < -3/2*L
    linarith only [p]
  · simp only
    ring
  all_goals norm_num; field_simp; ring

def child (side : Bool) (L : ℝ) (z : V2) : V2 :=
  (signX side (35/4*L-z.2),35/4*L+z.1)

def region (side : Bool) (L : ℝ) := child side L ⁻¹' convexHull ℝ (fork L)

theorem child_convex (side : Bool) (L : ℝ) : Convex ℝ (region side L) := by
  intro x hx y hy b c hb hc sum
  have lin : child side L (b • x + c • y) = b • child side L x + c • child side L y := by
    rw [show c = 1-b by linarith]
    cases side <;> ext <;> simp [child,signX] <;> ring
  change child side L _ ∈ convexHull ℝ (fork L)
  rw [lin]
  exact convex_convexHull ℝ _ hx hy hb hc sum

theorem child_point (side : Bool) (L : ℝ) (z : V2) (i : Fin 10)
    (h : child side L z = L • Fork.tile L i) : z ∈ region side L :=
  subset_convexHull ℝ _ ⟨i,h.symm⟩

def lower (side : Bool) (L : ℝ) :=
  L * ((if side then Fork.U (1/L) else Fork.Z (1/L))-35/4)

theorem slanted (big : 40000 ≤ L) (side : Bool) :
    lower side L < -9/4*L ∧
    (lower side L,-(9/20)-17/20/L*lower side L) ∈ region side L := by
  have p : 0 < L := by linarith
  have a := Fork.scaled (by linarith : 10000 ≤ L)
  constructor
  · have h : (if side then Fork.U (1/L) else Fork.Z (1/L)) < 1 := by
      split <;> linarith only [a.uh,a.zh,a.hi]
    unfold lower
    linarith only [mul_lt_mul_of_pos_left h p,p]
  cases side
  · apply child_point _ _ _ 3
    have h := a.right
    field_simp at h
    ext <;> norm_num [child,signX,lower,Fork.tile,Fork.vertex] <;> field_simp <;>
      linarith only [h]
  apply child_point _ _ _ 0
  have h := a.left
  field_simp at h
  ext <;> norm_num [child,signX,lower,Fork.tile,Fork.vertex] <;> field_simp <;>
    linarith only [h]

theorem child_slim (big : 40000 ≤ L) (side : Bool) : Slim (region side L) L := by
  have p : 0 < L := by linarith
  obtain ⟨a,b⟩ := slanted big side
  apply slim_extend (child_convex side L) p a b
  · apply child_point side L _ (if side then 9 else 4)
    cases side <;> ext <;> norm_num [child,signX,Fork.tile,Fork.vertex] <;> field_simp <;> ring
  · apply child_point side L _ (if side then 8 else 5)
    cases side <;> ext <;> norm_num [child,signX,Fork.tile,Fork.vertex] <;> ring
  · apply child_point side L _ (if side then 7 else 6)
    cases side <;> ext <;> norm_num [child,signX,Fork.tile,Fork.vertex] <;> field_simp <;> ring
  change child side L (0,2*L) ∈ convexHull ℝ (fork L)
  have h (i : Fin 10) : L • Fork.tile L i ∈ convexHull ℝ (fork L) :=
    subset_convexHull ℝ _ (Set.mem_range_self i)
  have e := h 8
  have f := h 5
  norm_num [Fork.tile,Fork.vertex,Prod.smul_mk] at e f
  rw [mul_comm L (35/4)] at e f
  cases side <;> norm_num [child,signX] <;>
    apply horizontal (convex_convexHull ℝ _) e f <;> linarith only [p]

theorem child_receiver (big : 40000 ≤ L) (side : Bool) : Receiver (region side L) L :=
  (child_slim big side).tests (by linarith) (child_convex side L)

theorem ceiling (big : 40000 ≤ L) (side : Bool) {z : V2} (h : z ∈ region side L) :
    z.1 ≤ 9/4*L := by
  have p : 0 < L := by linarith
  have bound : fork L ⊆ {y : V2 | y.2 ≤ 11*L} := by
    rintro _ ⟨i,rfl⟩
    have v := Opening.fork_nonneg big 6 i
    norm_num [Fork.score,Fork.plane,dot2] at v
    change L * (Fork.tile L i).2 ≤ 11*L
    linarith only [mul_le_mul_of_nonneg_left (show (Fork.tile L i).2 ≤ 11 by linarith) p.le]
  have cv : Convex ℝ {y : V2 | y.2 ≤ 11*L} := by
    intro x hx y hy b c hb hc s
    change x.2 ≤ _ at hx
    change y.2 ≤ _ at hy
    change b*x.2 + c*y.2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left hx hb,mul_le_mul_of_nonneg_left hy hc,
      congrArg (fun t => t*(11*L)) s]
  have k : 35/4*L+z.1 ≤ 11*L := convexHull_min bound cv h
  linarith only [k]

theorem overhang (big : 40000 ≤ L) (side : Bool) : ¬ World.Receiver (region side L) L := by
  intro h
  have c : 3*L ≤ 9/4*L := ceiling big side h.right
  linarith

theorem fork_all (big : 40000 ≤ L) :
    Slim (convexHull ℝ (fork L)) L ∧
    ∀ side, Slim (region side L) L ∧ Receiver (region side L) L ∧
      ¬ World.Receiver (region side L) L :=
  ⟨slim_of_receiver (convex_convexHull ℝ _) (Opening.fork_receiver big),
    fun i => ⟨child_slim big i,child_receiver big i,overhang big i⟩⟩

end VertexDecision.Universal.Fabric


import VertexDecision.UniversalAwningSocket
import VertexDecision.UniversalMouthCuts


noncomputable section
namespace VertexDecision.Universal.Awning
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit read)
open VertexDecision.Universal.Distance (Block Rail Box)
open Ten.World (Pose)
open Ten.Opening (Roof)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q}
    {x : XY} {p q : Pt} {i k : Sheet u h Q}


open Branches Ten.Opening
variable {d l : ℕ} {r δ : ℝ} {a : ℕ → Turn} {b j : Bool}
    {sense : Sheet u h Q → Bool} {z : V2}

open Distance (owner owner_used Bounded)
variable {s : ℝ} {D : Design Q s} {S : Tile (Regular.cell h v)}
    {T : Tile (Regular.cell h w)} {far : Bool} {l' : ℕ} {b' j' : Bool}
    {a' : ℕ → Turn} {δ' : ℝ}

open Distance (sheetArea Close Routed Transport)

variable {M : Sheet u h Q → Motion} {c : V2} {A B : Set V2}

theorem around (i : Wire.Frame u h Q) (f : (sheetArea M (.inl i)).Nonempty)
    (a : Box c 1 (sheetArea M (.inl i))) (b : Box c 1 B) : Close M (.inl i) B := by
  intro x k
  obtain ⟨z,l⟩ := f
  have e : 1+1 ≤ Distance.margin (.inl i : Sheet u h Q) := by cases i <;> norm_num [Distance.margin]
  exact ⟨z,subset_convexHull ℝ _ l,(dist_triangle x c z).trans
    ((add_le_add (b _ k) ((dist_comm _ _).trans_le (a _ l))).trans e)⟩

theorem stage_close (p : Ready sense L v S) (tr : Transport D M) (small : Bounded D (1/100)) :
    Close M (Regular.cell h v) (stage D S) := by
  refine around _ ?_ ((tr.tiles small v).mono (by norm_num)) ((p.stage_bound small).mono (by norm_num))
  rw [sheetArea,Block.stock]
  have k : ∃ x, x ∈ Trunk.tile u (Block.cell v) (Block.dirs u h v) := by
    unfold Trunk.tile
    dsimp only
    split
    next e =>
      have a : 0 < (Trunk.tips u (Block.cell v) (Block.dirs u h v)).length := by omega
      exact ⟨_,List.getElem_mem a⟩
    exact ⟨_,List.mem_append_right _ (List.Mem.head _)⟩
  obtain ⟨x,z⟩ := k
  exact ⟨_,_,⟨x,z,rfl⟩,rfl⟩

theorem layer_close (tr : Transport D M) (small : Bounded D (1/100)) (ok : Decorated d L a)
    (len : Short d L) (g : l ≤ d+3) : Close M (Regular.edge e) (layer D sense L e d a b j l) := by
  refine around _ ?_ ((tr.rails small e).mono (by norm_num))
    ((layer_bound small ok len g).mono (by norm_num))
  rw [sheetArea,Rail.stock]
  exact ⟨_,_,⟨_,List.Mem.head _,rfl⟩,rfl⟩

theorem stage_fits (p : Ready sense L v S) (tr : Routed D M) :
    (Distance.sheetBand (Regular.cell h v)).fits (stage D S) :=
  tr.fits (stage_close p tr.frame tr.small)

theorem layer_fits (tr : Routed D M) (ok : Decorated d L a)
    (len : Short d L) (g : l ≤ d+3) :
    (Distance.sheetBand (Regular.edge e)).fits (layer D sense L e d a b j l) :=
  tr.fits (layer_close tr.frame tr.small ok len g)

end VertexDecision.Universal.Awning


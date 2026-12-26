import VertexDecision.AtlasLists
import VertexDecision.FiniteCorners

noncomputable section
namespace VertexDecision.Trace.Build.Atlas
open Flare Cap Tilt Lock VertexDecision.Array Scan
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option Elab.async false

attribute [local instance] Library.lab Library.test Library.rods

abbrev M := Fin (Fintype.card Library.Model)
abbrev J := Fin (Fintype.card Library.Token)

def shape : Library.Model ≃ M := Fintype.equivFin _
def code : Library.Token ≃ J := Fintype.equivFin _

def part (i : Library.Model) (p : {x // x ∈ Library.form i}) : Library.Token :=
  ⟨p.val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr p.property⟩⟩

def shelf (i : Library.Model) := (Library.form i).attach.map (fun x => code (part _ x))

def atlas : Book M J where
  corners i := shelf (shape.symm i)
  after i x y := Library.after (shape.symm i) (code.symm x) (code.symm y)
  before i x y := Library.before (shape.symm i) (code.symm x) (code.symm y)
  xy i h x y := Library.table (shape.symm i) h (code.symm x) (code.symm y)

theorem atlas_mem (i : Library.Model) (x : Library.Token) :
    code x ∈ atlas.corners (shape i) ↔ x.val ∈ Library.form i := by
  change code x ∈ shelf (shape.symm (shape i)) ↔ _
  rw [shape.symm_apply_apply]
  simp only [shelf,List.mem_map,List.mem_attach,true_and,code.injective.eq_iff]
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · intro h
    exact ⟨⟨x.val,h⟩,Subtype.ext rfl⟩

variable {m n : ℕ} (Q : Fin m → Equation (Fin n))
local notation "A" => printKit Q
local notation "U" => Skeleton.Panels (boards Q)
local notation "R" => Kit.Flag (printKit Q)

def ident (u : U) := ((panelList Q).names u).val
def key (x : R) := code (token Q x)
def label (u : U) := shape (model Q u)

theorem ident_inj : Function.Injective (ident Q) :=
  fun _ _ h => (panelList Q).names.injective (Fin.ext h)

theorem address (x y : R) :
    ident Q x.1 = ident Q y.1 ∧ key Q x = key Q y ↔ x = y := by
  rw [sameFlag Q x y,(ident_inj Q).eq_iff,key,key,code.injective.eq_iff]

theorem token_at (u : U) (j : J) :
    j ∈ atlas.corners (label Q u) ↔ ∃ x : R, x.1 = u ∧ key Q x = j := by
  rw [label,← code.apply_symm_apply j,atlas_mem,model_ok]
  constructor
  · intro h
    exact ⟨⟨u,⟨(code.symm j).val,h⟩⟩,rfl,congrArg code (Subtype.ext rfl)⟩
  · rintro ⟨x,rfl,t⟩
    have e : token Q x = code.symm j := code.injective t
    rw [← e]
    exact x.2.property

theorem shelf_length (u : U) : (atlas.corners (label Q u)).length ≤ 18 := by
  simp only [atlas,shelf,label,Equiv.symm_apply_apply,List.length_map,List.length_attach]
  rw [model_ok]
  exact sheet_bound fixedS (boards Q).valid u

theorem chart_coord (root : U) (entry : U → R) (x : R) :
    atlas.xy (label Q x.1) (decide (ident Q x.1 = ident Q root)) (key Q (entry x.1)) (key Q x) =
      (boards Q).punched fixed_tiny root entry x := by
  simp only [atlas,label,key,(ident_inj Q).eq_iff,Equiv.symm_apply_apply]
  exact lookup Q root entry x

end VertexDecision.Trace.Build.Atlas

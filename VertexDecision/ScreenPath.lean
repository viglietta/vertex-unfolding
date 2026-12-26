import VertexDecision.FrameShell
import VertexDecision.CoreScreen
import VertexDecision.WallCompatible
import VertexDecision.RimHeight
import VertexDecision.BankActual

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare WallLine Outline Patch Filter _root_.Topology Separation Transverse
open scoped Classical
set_option synthInstance.maxSize 16384


open DiskSection Plates

variable {U K R : Type} {A : Pins U K R} [Fintype R]
variable (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) {j : A.Tile} {sel : Nonroot j → Fin 3} (S : A.Design sel)
    (h ν depth d r : ℝ) (τ : A.Lift sel)

def sheetAt : Vertex (Belt R) A.WallIndex sel → V3
  | .inl i => D.platform X pos δ S h ν d r (.inl i)
  | .inr (i,e) => D.realPoint X pos δ S h ν depth d r τ (Patch.read e) i

def scaffold := Sum.elim (D.sheetAt X pos δ S h ν depth d r τ) (pos d)

theorem scaffold_cont (x) : Continuous (fun r => D.scaffold X pos δ S h ν depth d r τ x) := by
  rcases x with (i|⟨i,e⟩)|i
  · change Continuous (fun _ : ℝ => realize (δ d) D.H (D.low X pos d i))
    exact continuous_const
  · exact D.realPoint_cont S X pos δ h ν depth d τ _ _
  change Continuous (fun _ : ℝ => pos d i)
  exact continuous_const

theorem sheet_original (x) :
    D.sheetAt X pos δ S h ν depth d r τ (Patch.corner x) = D.platform X pos δ S h ν d r x := by
  cases x <;> rfl

theorem scaffold_eq (C : Cladding A.WallIndex sel)
    (a : ∀ c m i, C.loc c (.inr (m,i)) = D.realPoint X pos δ S h ν depth d r τ (.inr (m,c)) i) :
    D.scaffold X pos δ S h ν depth d r τ =
    assign (pos d) (D.platform X pos δ S h ν d r) C := by
  funext x
  rcases x with x|b
  · rcases source_cases sel x with ⟨i,rfl⟩|⟨c,m,i,rfl⟩
    · exact (D.sheet_original X pos δ S h ν depth d r τ i).trans (on_corner _ _ _).symm
    change D.realPoint X pos δ S h ν depth d r τ (Patch.read (Patch.tag m c)) i =
      topPos _ _ (.inr (i,Patch.tag m c))
    rw [read_tag,on_mark,a]
  rfl

theorem sheet_under (short : ∀ c, Patch.Frame.Short (S.patch c).rates depth) :
    A.plan.Under A.plates.special sel (D.platform X pos δ S h ν d 0)
      (D.sheetAt X pos δ S h ν depth d 0 τ) := by
  refine ⟨D.sheet_original X pos δ S h ν depth d 0 τ,?_⟩
  intro c m i
  simp only [sheetAt,read_tag]
  let a := A.plan.arranged A.plates.special sel S.order c
  let v := D.platform X pos δ S h ν d 0
  rw [← marks_order _ (S.order c)]
  apply Blueprint.deep_rim (f := D.facePlan X pos δ S h ν d 0 τ c) _ _ _ _ (short c) m i
  · exact ⟨.inr a.a,by change Sum.inr a.a ∈ marks a; simp [marks],rfl⟩
  · exact ⟨.inr a.b,by change Sum.inr a.b ∈ marks a; simp [marks],rfl⟩
  · exact ⟨a.c,by change a.c ∈ marks a; simp [marks],rfl⟩
  exact (S.patch c).deep v (.inr a.a) (.inr a.b) a.c (D.upperLine h 0 + nudgeHeight (τ c) 0)

end VertexDecision.Cap.Pins.Parameters

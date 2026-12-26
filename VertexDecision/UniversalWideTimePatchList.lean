import VertexDecision.UniversalWideTimePatchTime

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)
open Decor (Weld Sound)
open Decor.Time (BaseData Job Request)
open Printer
open VertexDecision.Universal.Lattice.Time.SourceTable (scale pos scaleT)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false



open DiskSection
open VertexMachine.Board (Small)
variable {A B : Type} {w : A → Word} {v : B → Word}

def allOf (I : Type) [Fintype I] := Scan.order (Fintype.equivFin I)

theorem allOf_mem {I : Type} [Fintype I] (i : I) : i ∈ allOf I := Scan.order_all _ _

theorem allOf_unique (I : Type) [Fintype I] : (allOf I).Nodup := by
  exact (List.nodup_finRange _).map (Fintype.equivFin I).symm.injective

theorem fixedListT {I : Type} (l : List I) (f : A → I → Word)
    (ok : ∀ i, Fast w fun x => f x i) : Rows w (fun _ => l) f := by
  induction l with
  | nil => exact Fast.const []
  | cons i l ih => exact (ok i).pair ih

variable {p : A → Patch}

def panelCode (p : Patch) (f : ShortBand.Panel) :=
  encodeList ((ShortBand.cycle p.choice f).map fun i => Print.xyz (patchPoint p i))

theorem pieceT (h : Fast w fun x => patchCode (p x)) (f : ShortBand.Panel) :
    Fast w fun x => panelCode (p x) f := by
  apply patchChoiceT h (fun g x => encodeList ((ShortBand.cycle g f).map
    fun i => Print.xyz (patchPoint (p x) i)))
  exact fun g => fixedListT _ _ (patchPointT h)

theorem dotsT (h : Fast w fun x => patchCode (p x)) :
    Rows w (fun _ => allOf (Option ShortBand.Index))
      (fun x i => Print.xyz (patchPoint (p x) (.inr i))) :=
  fixedListT _ _ (fun i => patchPointT h (.inr i))

theorem panelsT (h : Fast w fun x => patchCode (p x)) :
    Rows w (fun _ => allOf ShortBand.Panel) (fun x => panelCode (p x)) :=
  fixedListT _ _ (pieceT h)

def extend {X D : Type} (l : List X) (d : List D) (I : Type) [Fintype I] :
    List (X ⊕ D × I) := l.map Sum.inl ++ (List.product d (allOf I)).map Sum.inr

theorem extend_all {X D : Type} {l : List X} {d : List D} {I : Type} [Fintype I]
    (a : ∀ i, i ∈ l) (b : ∀ i, i ∈ d) (i : X ⊕ D × I) : i ∈ extend l d I := by
  rcases i with i|⟨j,k⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem (a i))
  exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_product.mpr ⟨b j,allOf_mem k⟩))

theorem extend_unique {X D : Type} {l : List X} {d : List D} (I : Type) [Fintype I]
    (a : l.Nodup) (b : d.Nodup) : (extend l d I).Nodup := by
  refine List.nodup_append.mpr ⟨a.map Sum.inl_injective,
    (b.product (allOf_unique I)).map Sum.inr_injective,?_⟩
  simp

theorem extendT {X D : A → Type} {l : ∀ x, List (X x)} {d : ∀ x, List (D x)}
    {I : Type} [Fintype I] {code : ∀ x, D x → Word} {f : ∀ x, X x ⊕ D x × I → Word}
    (a : Rows w l (fun x i => f x (.inl i))) (b : Rows w d code)
    (new : ∀ {B : Type} {v : B → Word} (j : B → A) (i : ∀ x, D (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => code (j x) (i x)) →
      Rows v (fun _ => allOf I) (fun x k => f (j x) (.inr (i x,k)))) :
    Rows w (fun x => extend (l x) (d x) I) f := by
  apply Source.append
  · exact a.change fun x => by rw [List.map_map]; rfl
  have z := Source.bind b (d:=fun x k => f x (.inr k))
    (f:=fun x i => (allOf I).map (Prod.mk i)) (fun j i g h =>
      (new j i g h).change fun _ => by rw [List.map_map]; rfl)
  exact z.change fun x => by rw [List.map_map]; rfl


end VertexDecision.Universal.WideTime

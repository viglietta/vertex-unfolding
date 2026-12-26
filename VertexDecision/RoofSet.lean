import VertexDecision.ExecutableOutline
import VertexDecision.Listing
import VertexDecision.RoofSolve

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Patch

structure RoofSet (T P : Type) where
  tiles : Listing T
  labels : Listing P

namespace RoofSet
variable {T P : Type} (l : RoofSet T P)

def raw : Listing (Raw T P) :=
  let left := (Listing.fin 3).prod l.tiles
  left.sum (left.sum ((Listing.fin 3).prod (Listing.bool.prod l.labels)))

variable [DecidableEq T] [DecidableEq P]

def joins (j : T) : Listing (Join j P) :=
  (l.tiles.filter (fun t => t ≠ j)).sum l.labels

variable {j : T} (sel : Nonroot j → Fin 3)

def regular (a : Raw T P) : Bool :=
  !((l.joins j).data.any fun i => decide (chosen sel i = a))

theorem regular_iff (a : Raw T P) :
    l.regular sel a ↔ a ∉ Set.range (chosen sel) := by
  simp [regular,Set.mem_range,(l.joins j).all]

def ordinary : Listing (Ordinary P sel) :=
  ⟨l.raw.data.filterMap (fun a => if h : l.regular sel a then
    some ⟨a,(l.regular_iff sel a).mp h⟩ else none),by
    intro i
    apply List.mem_filterMap.mpr
    refine ⟨i.val,l.raw.all _,?_⟩
    rw [dite_eq_left ((l.regular_iff sel _).mpr i.property)]⟩

def check : Listing (GridSweep.Check (Ordinary P sel) (Join j P)) :=
  ((Listing.fin 3).prod (l.ordinary sel)).sum (l.joins j)

def arrange (u : Listing T) (t : T) : Fin u.unique.length :=
  ⟨u.unique.idxOf t,List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (u.all t))⟩

omit [DecidableEq P] in
theorem arrange_inj (u : Listing T) : Function.Injective (arrange u) := by
  intro i j h
  have e := congrArg (fun p => u.unique.get p) h
  simpa [arrange,List.idxOf_get] using e

end RoofSet

variable {U K R : Type} [DecidableEq U] [DecidableEq R] [Fintype R]
  (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es) (r : R ≃ Fin (Fintype.card R))

def roofSet : RoofSet A.Tile A.WallIndex :=
  ⟨⟨tiles A es all r,tiles_all A es all r⟩,
   ⟨(walls A r).filterMap id,fun p => List.mem_filterMap.mpr ⟨some p,walls_all A r _,rfl⟩⟩⟩

end VertexDecision.Scan

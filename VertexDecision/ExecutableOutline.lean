import VertexDecision.OrbitMate
import VertexDecision.GridCompute
import VertexDecision.InputKey

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Plates Cap.Patch.Select

variable {U K R : Type} [DecidableEq U] [DecidableEq R] [Fintype R]
  (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es) (r : R ≃ Fin (Fintype.card R))

def product {m : ℕ} (r : R ≃ Fin (Fintype.card R)) :=
  ((Equiv.prodComm R (Fin m)).trans (Equiv.prodCongr (Equiv.refl _) r)).trans finProdFinEquiv

def pairs (m : ℕ) := (List.finRange (m*Fintype.card R)).map (product r).symm

omit [DecidableEq U] [DecidableEq R] in
theorem pairs_all {m : ℕ} (x : R × Fin m) : x ∈ pairs r m :=
  List.mem_map.mpr ⟨_,List.mem_finRange (product r x),(product r).symm_apply_apply x⟩

omit [DecidableEq U] [DecidableEq R] in
theorem pairs_size (m : ℕ) : (pairs r m).length = m*Fintype.card R := by simp [pairs]

def unlabel (v : Belt R) : Option A.WallIndex :=
  if h : v = (A.along.symm A.root,2) then none else some ⟨v,h⟩

def walls := (pairs r 4).map (unlabel A)

omit [DecidableEq U] in
theorem walls_all (w : Option A.WallIndex) : w ∈ walls A r := by
  apply List.mem_map.mpr
  refine ⟨label A w,pairs_all _ _,?_⟩
  cases w with
  | none => exact dite_eq_left rfl
  | some v =>
    change (if h : v.val = A.plates.key then none else some (⟨v.val,h⟩ : A.WallIndex)) = _
    rw [dite_eq_right v.property]

omit [DecidableEq U] in
theorem walls_size : (walls A r).length = 4*Fintype.card R := by
  rw [walls,List.length_map,pairs_size]

def tiles : List A.Tile :=
  (pairs r 6).filterMap fun z =>
    if h : tile A es z then some ⟨z,(tile_iff A es all z).mp h⟩ else none

theorem tiles_all (z : A.Tile) : z ∈ tiles A es all r := by
  apply List.mem_filterMap.mpr
  refine ⟨z.val,pairs_all _ _,?_⟩
  rw [dite_eq_left ((tile_iff A es all _).mpr z.property)]

theorem tiles_size : (tiles A es all r).length ≤ 6*Fintype.card R :=
  (List.length_filterMap_le _ _).trans_eq (pairs_size r _)

def free (x : R) := !(es.any fun i => decide (A.pin (.inr i) = x))

omit [DecidableEq U] [Fintype R] in
theorem free_iff (all : ∀ i, i ∈ es) (x : R) : free A es x ↔ A.Keep x := by
  simp [free,Pins.Keep,all]

def bottoms : List A.Bottom :=
  (order r).filterMap fun x =>
    if h : free A es x then some ⟨x,(free_iff A es all x).mp h⟩ else none

omit [DecidableEq U] in
theorem bottoms_all (x : A.Bottom) : x ∈ bottoms A es all r := by
  apply List.mem_filterMap.mpr
  refine ⟨x.val,order_all _ _,?_⟩
  rw [dite_eq_left ((free_iff A es all _).mpr x.property)]

omit [DecidableEq U] in
theorem bottoms_size : (bottoms A es all r).length ≤ Fintype.card R :=
  (List.length_filterMap_le _ _).trans_eq (order_size r)

def outline : InputKey (Belt R) A.Tile A.WallIndex :=
  ⟨base A es,mate A es all,wall A es all,special A,walls A r⟩

theorem fits : (outline A es all r).Fits A.plan A.plates.special :=
  ⟨base_eq A es all,mate_eq A es all,wall_eq A es all,rfl,walls_all A r⟩

end VertexDecision.Scan

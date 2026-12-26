import VertexDecision.UniversalRegularMounted
import VertexDecision.UniversalBoughRail

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Sheet Frame route)
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q} {x : XY}
set_option synthInstance.maxSize 16384

open scoped Classical

theorem independent : Function.Injective axis := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [axis,spin,turn]

theorem index (p q : Pt) : ∃ i : Fin 4, ∀ j, realPt (q-p) = axis j → j = i := by
  by_cases h : ∃ i, realPt (q-p) = axis i
  · obtain ⟨i,w⟩ := h
    exact ⟨i,fun j a => independent (a.symm.trans w)⟩
  exact ⟨0,fun j a => (h ⟨j,a⟩).elim⟩

theorem narrow (h : 0 < u) (ok : ¬ Bough.Mark v) : simple h v := by
  obtain ⟨p,q,b⟩ := Bough.narrow h ok
  obtain ⟨i,a⟩ := index (Block.cell v) p
  obtain ⟨j,d⟩ := index (Block.cell v) q
  refine ⟨i,j,?_⟩
  rintro k ⟨⟨e,f⟩,c,s⟩
  change Block.cell v = socket e f at c
  change realPt (other e f - socket e f) = axis k at s
  rcases b _ (Bough.used c).2 with rfl|rfl
  · exact .inl (a k (c.symm ▸ s))
  exact .inr (d k (c.symm ▸ s))

theorem connected_tip (v : Distance.Block Q) {x : XY}
    (w : (cell h v,x) ∈ Exclusive.slots (route u h Q).board.pins) :
    x ∈ Trunk.tips u (Block.cell v) (Block.dirs u h v) := by
  obtain ⟨p,g,k⟩ := Exclusive.slot_iff.mp w
  have z : ∃ k, paired (cell h v) k x := by
    rcases List.mem_append.mp g with z|z
    · rcases List.mem_append.mp z with f|r
      · obtain ⟨⟨i,j,l,r⟩,lp,rfl⟩ := List.mem_map.mp f
        obtain rfl : l = r := Outlet.same _ lp
        simp only [Pin.map] at k
        rcases k with k|k
        · obtain ⟨b,g⟩ := Prod.mk.inj k
          exact ⟨.inl j,.inl (by rw [b,g]; exact (route u h Q).old.pins _ lp)⟩
        obtain ⟨b,g⟩ := Prod.mk.inj k
        exact ⟨.inl i,.inr (by rw [b,g]; exact (route u h Q).old.pins _ lp)⟩
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
      rcases k with k|k <;> cases (Prod.mk.inj k).1
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp z
    rcases k with k|k
    · exact (apart v (.inr (.inr l) : Rail u h Q) (Sum.inl.inj (Prod.mk.inj k).1)).elim
    cases (Prod.mk.inj k).1
  obtain ⟨_,k⟩ := z
  obtain ⟨e,f,p,_,z⟩ := pair k
  obtain ⟨g,r⟩ := Bough.used p
  rw [z,lines v e f p]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨Trunk.near_iff.mpr g,decide_eq_true r⟩)

end VertexDecision.Universal.Regular

import VertexDecision.UniversalSpliceRead

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Trace.Build Ten.World Tilt
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {d : ℕ}
    {r : Rims flip} {a : Sound D} {L : ℚ}
variable [Fintype F] {s : Seating r a L} {root : F} {t : D.graph.Tree}
    {c : Exclusive.Clear D.pins} {big : 40000 ≤ L} {f : Face D d → V2 → V2}
    {X : F → Pose} {Y : Branch D d → Pose}

namespace Reading
variable (h : Reading s root t c big f X Y)
include h

theorem origin (w : Weld D) : (s.chart X w false).view 0 = (s.chart X w true).view 0 := by
  have q := h.oldPin _ (List.get_mem _ (key a w))
  rw [at_weld] at q
  simp only at q
  rw [Pose.origin,Pose.origin]
  simp only [Seating.chart,compose]
  congr 1
  cases e : flip w
  · simpa [main,e] using q
  simpa [main,e] using q.symm

theorem branchPin (w : Weld D) (j : Bool) (i : Fin (d+3)) :
    (s.localPos X Y w ((Stock.graph d).left (some (j,i)))).view
        (real2 (Stock.outgoing L d (some (j,i)))) =
      (s.localPos X Y w ((Stock.graph d).right (some (j,i)))).view
        (real2 (Stock.incoming L d (some (j,i)))) := by
  let z : Stock.Arm d := (j,i)
  have eq := h.placement.2.2 (.inr (w,z))
  change f (.inr (w,z)) (real2 (Stock.outgoing L d (some z))) =
    f (copy flip w (Stock.node d j (i.val+1)))
      (if i = last d then r.side w j else real2 (Stock.incoming L d (some z))) at eq
  have mem : real2 (Stock.outgoing L d (some z)) ∈ Stock.shown L d (.inr z) := by
    rw [Stock.shown_eq]
    exact Stock.existsAt L d (.inl (some z))
  rw [h.extra _ _ _ mem] at eq
  apply smul_right_injective _ (s.good w).ne'
  change s.size w • (Y (w,z)).view (real2 (Stock.outgoing L d (some z))) =
    s.size w • (s.localPos X Y w (Stock.node d j (i.val+1))).view
      (real2 (Stock.incoming L d (some z)))
  rw [eq]
  by_cases il : i = last d
  · have e : i.val+1 = d+3 := by rw [il]; rfl
    rw [Stock.node,dite_eq_right (by omega),ite_eq_left il]
    change f (.inl (main flip w false)) (r.side w j) =
      s.size w • (s.chart X w false).view (real2 (Stock.incoming L d (some (j,i))))
    rw [h.source _ _ (r.present w j),s.side,Stock.incoming,ite_eq_left e,s.endPlaced]
  have ne : i.val ≠ d+2 := fun u => il (Fin.ext u)
  have p : i.val + 1 < d+3 := by omega
  let v : Stock.Arm d := (j,⟨i.val+1,p⟩)
  have b : real2 (Stock.incoming L d (some z)) ∈ Stock.shown L d (.inr v) := by
    have k := Stock.existsAt L d (.inr (some z))
    change real2 (Stock.incoming L d (some z)) ∈
      Lock.Plate.corners (Stock.rim L d (Stock.node d j (i.val+1))) at k
    rw [Stock.node,dite_eq_left p] at k
    rw [Stock.shown_eq]
    exact k
  rw [Stock.node,dite_eq_left p,ite_eq_right il]
  exact h.extra w v _ b

end Reading

end VertexDecision.Universal.Decor

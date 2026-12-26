import VertexDecision.UniversalExclusiveUnit

noncomputable section
namespace VertexDecision.Universal.Exclusive
open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (station Address blockAt endpiece insertAt LeadsOf Parts
  pinset layoutData jobs)
open VertexDecision.Universal.Wire (route onTap)

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

theorem tagged {p : Address Q} {x : Lattice.Parts Q × XY} (h : x ∈ slots (pinset u hu p)) :
    x.1.1 = p ∧ (x.1.2,x.2) ∈ slots (blockAt u hu x.1.1).data.pins := by
  obtain ⟨y,k,rfl⟩ := mapped.mp h
  exact ⟨rfl,k⟩

theorem stations (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Clear (layoutData u hu Q).pins := by
  apply packet (g:=pinset u hu) (l:=jobs Q) (Finset.nodup_toList _)
  · intro p
    exact (station_ok hu p.val.port.slot p.val.port.num p.val.dev).map (insertAt p).injective
  intro i j ne x a b
  exact ne ((tagged a).1.symm.trans (tagged b).1)

theorem open_local (l : LeadsOf u hu Q) :
    ((endpiece l).2,(route u hu Q).site l) ∉ slots (blockAt u hu (endpiece l).1).data.pins := by
  rw [Wire.site_eq,Wire.align]
  rcases l with ⟨p,i|j⟩
  · simp only [onTap,Sum.elim_inl,p.property]
    exact first _ _ _ _ i
  have h : p.val.peer.left = false := by
    change (!p.val.left) = false
    rw [p.property]; rfl
  simp only [onTap,Sum.elim_inr,h]
  exact last _ _ _ _ j

theorem open_lead (l : LeadsOf u hu Q) :
    (endpiece l,(route u hu Q).site l) ∉ slots (layoutData u hu Q).pins := by
  intro h
  rw [slots,layoutData,List.flatMap_assoc] at h
  obtain ⟨p,_,k⟩ := List.mem_flatMap.mp h
  exact open_local l (tagged (p:=p) k).2

theorem frame_ok (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Clear (Wire.frame u hu Q).pins :=
  homogeneous Outlet.same Outlet.no_loop (Outlet.no_reuse hu Q)

theorem open_frame (l : LeadsOf u hu Q) :
    ((route u hu Q).base l,(route u hu Q).site l) ∉ slots (Wire.frame u hu Q).pins := by
  intro h
  obtain ⟨p,k,e⟩ := slot_iff.mp h
  rcases e with a|a
  · exact Outlet.unused l k (congrArg Prod.snd a)
  exact Outlet.unused l k ((congrArg Prod.snd a).trans (Outlet.same p k).symm)

end VertexDecision.Universal.Exclusive

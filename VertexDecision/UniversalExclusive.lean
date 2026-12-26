import VertexDecision.UniversalExclusiveBanks

noncomputable section
namespace VertexDecision.Universal.Exclusive
open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (LeadsOf layoutData)
open VertexDecision.Universal.Wire (frame route Sheet)
open scoped Classical

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

def internal (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) : List (Pin (Sheet u hu Q)) :=
  (frame u hu Q).pins.map (Pin.map Sum.inl) ++
    (layoutData u hu Q).pins.map (Pin.map Sum.inr)

def external (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  (faces (LeadsOf u hu Q)).map (route u hu Q).pin

theorem internal_ok (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Clear (internal u hu Q) := by
  apply Clear.append ((frame_ok hu Q).map Sum.inl_injective)
    ((stations hu Q).map Sum.inr_injective)
  intro x a b
  obtain ⟨_,_,rfl⟩ := mapped.mp a
  obtain ⟨_,_,e⟩ := mapped.mp b
  cases congrArg Prod.fst e

theorem external_ok (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Clear (external u hu Q) := by
  apply homogeneous
  · intro p h
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
    rfl
  · intro p h
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
    nofun
  rw [external,List.map_map]
  exact List.Nodup.map Outlet.unique (Finset.nodup_toList _)

theorem separate {x : Sheet u hu Q × XY} (a : x ∈ slots (internal u hu Q))
    (b : x ∈ slots (external u hu Q)) : False := by
  obtain ⟨p,hp,k⟩ := slot_iff.mp b
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hp
  rw [internal,slots,List.flatMap_append] at a
  rcases List.mem_append.mp a with h|h
  · obtain ⟨⟨j,z⟩,w,rfl⟩ := mapped.mp h
    rcases k with k|k
    · change ((Sum.inl j : Sheet u hu Q),z) = (.inl ((route u hu Q).base l),(route u hu Q).site l) at k
      obtain ⟨rfl,rfl⟩ := And.intro (Sum.inl.inj (congrArg Prod.fst k)) (congrArg Prod.snd k)
      exact open_frame l w
    cases congrArg Prod.fst k
  obtain ⟨⟨j,z⟩,w,rfl⟩ := mapped.mp h
  rcases k with k|k
  · cases congrArg Prod.fst k
  change ((Sum.inr j : Sheet u hu Q),z) = (.inr (Lattice.endpiece l),(route u hu Q).site l) at k
  obtain ⟨rfl,rfl⟩ := And.intro (Sum.inr.inj (congrArg Prod.fst k)) (congrArg Prod.snd k)
  exact open_lead l w

theorem clear (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Clear (route u hu Q).board.pins :=
  (internal_ok hu Q).append (external_ok hu Q) (fun _ => separate)

theorem injective (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Function.Injective (incidence (route u hu Q).board.pins) :=
  (clear hu Q).injective

end VertexDecision.Universal.Exclusive

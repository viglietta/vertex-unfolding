import VertexDecision.UniversalOutletPins

noncomputable section
namespace VertexDecision.Universal.Outlet
open Trace Trace.Build Wire
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (LeadsOf)
open scoped Classical
set_option maxRecDepth 4096

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

theorem arity (i : Frame u hu Q) : ((frame u hu Q).corners i).length ≤ 7 := by
  rcases i with a|⟨s,_|_⟩|l
  · exact Trunk.size _ _ _
  · exact show 6 ≤ 7 by decide
  · exact Trunk.arity _ _ _
  exact show 6 ≤ 7 by decide

theorem entrance (hu : 0 < u) (s : Site Q) :
    Trunk.post u (fromAt s) (loc s) ∈ (frame u hu Q).corners (support u hu s) := by
  rw [support]
  split
  next h =>
    have k : way s.1.kind s.1.left 0 = (0,45) := by
      cases s.1.kind <;> cases s.1.left <;> rfl
    simp only [fromAt,orig,loc,h,k,ite_true,VertexDecision.Universal.Wire.at_zero]
    exact Trunk.tap_mark u s.1
  next h =>
    rw [before s h]
    have e : step (loc (up s h)) (loc s) := by rw [← before s h]; exact edge s
    exact Trunk.retained _ e (show uses u hu (up s h) (loc s) from .inr (.inl ⟨s,h,rfl,rfl⟩))

theorem retained (e : Extra u hu Q) :
    let p := tie u hu e
    p.left ∈ (frame u hu Q).corners p.src ∧ p.right ∈ (frame u hu Q).corners p.dst := by
  rcases e with ⟨s,_|_⟩|l
  · exact ⟨entrance hu s,.head _⟩
  · exact ⟨.tail _ (.head _),Trunk.retained _ (Trunk.back (edge s))
      (show uses u hu s (fromAt s) from .inl rfl)⟩
  exact ⟨Trunk.retained _ (finish l)
    (show uses u hu (mouth l) (endAt l) from .inr (.inr ⟨l,rfl,rfl⟩)),.head _⟩

theorem marked (p : Pin (Frame u hu Q)) (h : p ∈ (frame u hu Q).pins) :
    p.left ∈ (frame u hu Q).corners p.src ∧ p.right ∈ (frame u hu Q).corners p.dst := by
  rcases List.mem_append.mp h with a|b
  · obtain ⟨q,k,rfl⟩ := List.mem_map.mp a
    exact Trunk.marked u (Trunk.mouths Q) q k
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp b
  exact retained e

theorem site_mark (l : LeadsOf u hu Q) :
    (route u hu Q).site l ∈ (frame u hu Q).corners ((route u hu Q).base l) :=
  .tail _ (.head _)

theorem same (p : Pin (Frame u hu Q)) (h : p ∈ (frame u hu Q).pins) : p.left = p.right := by
  rcases List.mem_append.mp h with a|b
  · obtain ⟨q,k,rfl⟩ := List.mem_map.mp a
    obtain ⟨⟨e,_|_⟩,_,rfl⟩ := List.mem_map.mp k <;> rfl
  obtain ⟨⟨s,_|_⟩|l,_,rfl⟩ := List.mem_map.mp b <;> rfl

theorem distinct_extra : Function.Injective (fun e : Extra u hu Q => (tie u hu e).left) := by
  intro a b eq
  simp only [entry] at eq
  exact addr_inj (pos_inj eq)

theorem no_reuse (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    ((frame u hu Q).pins.map Pin.left).Nodup := by
  simp only [frame,backbone,Trunk.board,List.map_append,List.map_map]
  apply List.Nodup.append
  · exact List.Nodup.map (Trunk.pin_inj hu) (Finset.nodup_toList _)
  · exact List.Nodup.map distinct_extra (Finset.nodup_toList _)
  intro x h k
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨e,_,eq⟩ := List.mem_map.mp k
  exact avoids (addr e) t ((entry e).symm.trans eq)

theorem reserved (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    ((frame u hu Q).pins.map Pin.left ++ (faces (LeadsOf u hu Q)).map (route u hu Q).site).Nodup := by
  apply List.Nodup.append (no_reuse hu Q) (List.Nodup.map unique (Finset.nodup_toList _))
  intro x h k
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,_,eq⟩ := List.mem_map.mp k
  exact unused l hp eq

theorem pin_unique {p q : Pin (Frame u hu Q)}
    (a : p ∈ (frame u hu Q).pins) (b : q ∈ (frame u hu Q).pins)
    (e : p.left = q.left) : p = q :=
  List.inj_on_of_nodup_map (no_reuse hu Q) a b e

theorem index_unique {i j : Fin (frame u hu Q).pins.length}
    (e : ((frame u hu Q).pins.get i).left = ((frame u hu Q).pins.get j).left) : i = j :=
  ((no_reuse hu Q).of_map Pin.left).get_inj_iff.mp
    (pin_unique (List.get_mem _ _) (List.get_mem _ _) e)

theorem no_loop (p : Pin (Frame u hu Q)) (h : p ∈ (frame u hu Q).pins) : p.src ≠ p.dst := by
  rcases List.mem_append.mp h with a|b
  · obtain ⟨q,k,rfl⟩ := List.mem_map.mp a
    obtain ⟨⟨e,_|_⟩,_,rfl⟩ := List.mem_map.mp k <;> nofun
  obtain ⟨⟨s,_|_⟩|l,_,rfl⟩ := List.mem_map.mp b
  · change support u hu s ≠ link u hu s
    rw [support]
    split <;> simp [link,VertexDecision.Universal.Wire.tile]
  · change link u hu s ≠ VertexDecision.Universal.Wire.tile u hu s
    simp [link,VertexDecision.Universal.Wire.tile]
  nofun

abbrev Contact (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  (Fin (frame u hu Q).pins.length × Bool) ⊕ LeadsOf u hu Q

def endpoint : Contact u hu Q → Frame u hu Q × XY
  | .inl (i,b) =>
    let p := (frame u hu Q).pins.get i
    if b then (p.src,p.left) else (p.dst,p.right)
  | .inr l => ((route u hu Q).base l,(route u hu Q).site l)

theorem endpoint_mem (a : Contact u hu Q) :
    (endpoint a).2 ∈ (frame u hu Q).corners (endpoint a).1 := by
  rcases a with ⟨i,_|_⟩|l
  · exact (marked _ (List.get_mem _ i)).2
  · exact (marked _ (List.get_mem _ i)).1
  exact site_mark l

theorem coordinate (i : Fin (frame u hu Q).pins.length) (b : Bool) :
    (endpoint (.inl (i,b) : Contact u hu Q)).2 = ((frame u hu Q).pins.get i).left := by
  cases b
  · exact (same _ (List.get_mem _ i)).symm
  rfl

theorem exclusive : Function.Injective (endpoint (Q:=Q) (hu:=hu)) := by
  rintro (⟨i,b⟩|l) (⟨j,c⟩|k) h <;> have e := congrArg Prod.snd h
  · rw [coordinate,coordinate] at e
    obtain rfl := index_unique e
    have ne := no_loop _ (List.get_mem (frame u hu Q).pins i)
    cases b <;> cases c
    · rfl
    · exact (ne (congrArg Prod.fst h.symm)).elim
    · exact (ne (congrArg Prod.fst h)).elim
    rfl
  · rw [coordinate] at e
    exact (unused k (List.get_mem _ i) e.symm).elim
  · rw [coordinate] at e
    exact (unused l (List.get_mem _ j) e).elim
  exact congrArg _ (unique e)

end VertexDecision.Universal.Outlet

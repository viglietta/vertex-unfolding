import VertexDecision.UniversalDeviceWire

noncomputable section
namespace VertexDecision.Universal.Device
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit LeadsOf Address Leads Parts Member)
open Wire (Sheet Frame route)
open Ten.World (Pose)
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {p : Address Q}
    {l : LeadsOf u h Q} {i : Fin 8} {z : Slot} {t : Build.Test} {L : ℚ} {x : XY}
open Regular (paired)
open VertexDecision.Universal.Lattice (StationPart blockAt)
variable {v : StationPart p} {k : Sheet u h Q}

def Reached (p : Address Q) (v : StationPart p) (k : Sheet u h Q) (x : XY) :=
  ∃ j : Leads u h p, terminal h p j = v ∧ k = outlet ⟨p,j⟩ ∧ x = (route u h Q).site ⟨p,j⟩

def Incoming (p : Address Q) (v : StationPart p) (k : Sheet u h Q) (x : XY) :=
  Reached p v k x ∨ ∃ w : StationPart p, k = pass h p w

theorem passive_pair (g : paired (pass h p v) k x) : Incoming p v k x := by
  rcases g with g|g
  · rcases List.mem_append.mp g with b|l
    · rcases List.mem_append.mp b with f|r
      · obtain ⟨_,_,e⟩ := List.mem_map.mp f
        cases congrArg Pin.src e
      obtain ⟨y,a,rfl'⟩ := List.mem_map.mp r
      obtain ⟨q,_,b⟩ := List.mem_flatMap.mp a
      obtain ⟨w,_,eq⟩ := List.mem_map.mp b
      subst y
      have v := congrArg Pin.src rfl'
      change (Sum.inr (Sigma.mk q w.src) : Sheet u h Q) = Sum.inr (Sigma.mk p _) at v
      obtain ⟨rfl,_⟩ := Sigma.mk.inj (Sum.inr.inj v)
      exact .inr ⟨w.dst,(congrArg Pin.dst rfl').symm⟩
    obtain ⟨_,_,e⟩ := List.mem_map.mp l
    cases congrArg Pin.src e
  rcases List.mem_append.mp g with b|l
  · rcases List.mem_append.mp b with f|r
    · obtain ⟨_,_,e⟩ := List.mem_map.mp f
      cases congrArg Pin.dst e
    obtain ⟨y,a,rfl'⟩ := List.mem_map.mp r
    obtain ⟨q,_,b⟩ := List.mem_flatMap.mp a
    obtain ⟨w,_,eq⟩ := List.mem_map.mp b
    subst y
    have v := congrArg Pin.dst rfl'
    change (Sum.inr (Sigma.mk q w.dst) : Sheet u h Q) = Sum.inr (Sigma.mk p _) at v
    obtain ⟨rfl,_⟩ := Sigma.mk.inj (Sum.inr.inj v)
    exact .inr ⟨w.src,(congrArg Pin.src rfl').symm⟩
  obtain ⟨⟨q,j⟩,_,e⟩ := List.mem_map.mp l
  have r := congrArg Pin.dst e
  change (Sum.inr (Sigma.mk q (terminal h q j)) : Sheet u h Q) = Sum.inr ⟨p,v⟩ at r
  obtain ⟨rfl,g⟩ := Sigma.mk.inj (Sum.inr.inj r)
  exact .inl ⟨j,eq_of_heq g,(congrArg Pin.src e).symm,(congrArg Pin.right e).symm⟩

def Selected (h : 0 < u) (p : Address Q) (v : StationPart p) (x : XY) :=
  (∃ j : Leads u h p, terminal h p j = v ∧ x = (route u h Q).site ⟨p,j⟩) ∨
  (∃ q ∈ (blockAt u h p).data.pins, (v,x) = (q.src,q.left) ∨ (v,x) = (q.dst,q.right))

theorem selected (g : (pass h p v,x) ∈ Exclusive.slots (route u h Q).board.pins) :
    Selected h p v x := by
  obtain ⟨q,hq,b⟩ := Exclusive.slot_iff.mp g
  rcases List.mem_append.mp hq with g|l
  · rcases List.mem_append.mp g with f|r
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp f
      rcases b with b|b <;> cases (Prod.mk.inj b).1
    obtain ⟨_,a,rfl⟩ := List.mem_map.mp r
    obtain ⟨p',_,g⟩ := List.mem_flatMap.mp a
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp g
    right
    rcases b with b|b
    · obtain ⟨e,t⟩ := Prod.mk.inj b
      obtain ⟨rfl,d⟩ := Sigma.mk.inj (Sum.inr.inj e)
      exact ⟨w,m,.inl (Prod.ext (eq_of_heq d) t)⟩
    obtain ⟨e,t⟩ := Prod.mk.inj b
    obtain ⟨rfl,d⟩ := Sigma.mk.inj (Sum.inr.inj e)
    exact ⟨w,m,.inr (Prod.ext (eq_of_heq d) t)⟩
  obtain ⟨⟨q,j⟩,_,rfl⟩ := List.mem_map.mp l
  rcases b with b|b
  · cases (Prod.mk.inj b).1
  obtain ⟨e,t⟩ := Prod.mk.inj b
  obtain ⟨rfl,d⟩ := Sigma.mk.inj (Sum.inr.inj e)
  exact .inl ⟨j,(eq_of_heq d).symm,t⟩

end VertexDecision.Universal.Device

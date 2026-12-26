import VertexDecision.RecordFrame

namespace VertexDecision.Scan
open Cap Cap.Outline Cap.Patch.Select
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000

variable {V T P B U : Type} {j : T} [DecidableEq P]
    (l : RoofSet T P) (k : InputKey V T P) (sel : Nonroot j → Fin 3)
    (nxt : Option P → Option P) (floor : Option P → B)

def sockets (p : P) (w : Option P) :=
  let xs := Listing.bool.prod (l.labels.prod (Listing.fin 3))
  xs.data.filter (fun r => decide ((if r.1 = true ∧ r.2.1 = p then none else some r.2.1) = w ∧
    r.2.2 ≠ 1))

theorem sockets_iff (p : P) (w : Option P) (a : Bool) (q : P) (i : Fin 3) :
    (a,q,i) ∈ sockets l p w ↔ host p a q = w ∧ i ≠ 1 := by
  unfold sockets
  rw [List.mem_filter,decide_eq_true_eq]
  have u := (Listing.bool.prod (l.labels.prod (Listing.fin 3))).all (a,q,i)
  rw [and_iff_right u]
  by_cases h : a = true ∧ q = p <;> simp [host,h]

def rimWall (w : Option P) : List (CoreV V P B sel) :=
  [.inl (.inl (k.base (k.wall w))),.inl (.inl (k.base (k.wall (nxt w)))),
    .inr (floor w),.inr (floor (nxt w))] ++
  (sockets l k.special w).map
    (fun r => .inl (Patch.corner (.inr (slot r.1 r.2.1 r.2.2))))

variable {k} {L : Outline V T P} {p : P} (h : k.Fits L p)
    {nxt} (e : ∀ w, nxt w = L.succ w)

include h e in
theorem rimWall_top (w : Option P) (x : Vertex V P sel) :
    Sum.inl x ∈ rimWall l k sel nxt floor w ↔ L.top p sel w (.inl x) := by
  simp only [rimWall,List.mem_append,List.mem_cons,List.not_mem_nil,List.mem_map,
    Sum.inl.injEq,or_false,reduceCtorEq,h.special,h.wall,h.base,e]
  change (x = _ ∨ x = _) ∨ _ ↔ _ ∨ _ ∨ _
  constructor
  · rintro ((a|b)|⟨⟨b,q,i⟩,m,rfl⟩)
    · subst x; exact .inl rfl
    · subst x; exact .inr (.inl rfl)
    · have v := (sockets_iff _ _ _ _ _ _).mp m
      exact .inr (.inr ⟨b,q,i,v.1,v.2,rfl⟩)
  · rintro (a|a|⟨b,q,i,t,r,u⟩)
    · exact .inl (.inl (Sum.inl.inj a))
    · exact .inl (.inr (Sum.inl.inj a))
    · exact .inr ⟨(b,q,i),(sockets_iff _ _ _ _ _ _).mpr ⟨t,r⟩,(Sum.inl.inj u).symm⟩

variable [Fintype P]
include e in
theorem rimWall_bottom (w : Option P) (x : B) :
    Sum.inr x ∈ rimWall l k sel nxt floor w ↔ Walls.feet L.perm floor w x := by
  simp [rimWall,e,Walls.feet]
  rfl

end VertexDecision.Scan

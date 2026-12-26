import VertexDecision.DiskShortShell

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)

    (p : ShortV V P B sel → V3)

local notation "U26" => L.shortUses special sel order chart C count g
local notation "Actual" => FaceOn p U26

theorem short_socket_contact (inj : Function.Injective p) {c : CoreF U P sel}
    {d : UnitDisk P sel} (h : Shell.shared Actual c d) :
    ∃ i, L.coreUses special sel order C count c (socket sel d i) := by
  obtain ⟨f,z,⟨x,u,rfl⟩,⟨y,v,e⟩⟩ := h
  obtain rfl := inj e
  obtain ⟨i|i,_,rfl⟩ := v
  · exact ⟨chart d i,u⟩
  contradiction

theorem short_wall_contact (inj : Function.Injective p) {c : CoreF U P sel}
    {d : UnitDisk P sel} {w : Option P}
    (lab : (shellEquiv special sel).symm (.inl c) = .inr (.inr w))
    (h : Shell.shared Actual c d) :
    ∃ b q, host special b q = w ∧ d = along (if b then second q else first q) := by
  obtain ⟨i,u⟩ := L.short_socket_contact special sel order chart C count g p inj h
  unfold coreUses shellUses at u
  rw [lab] at u
  refine L.slot_disk special sel order (standard sel) (x := .inl (.inr (i,d)))
    (f := DiskMap.side (DiskMap.reserve i 0)) u ?_
  exact ⟨DiskMap.base i,⟨rfl,.inl (DiskMap.reservation i 0).1⟩,rfl⟩

theorem short_mounts [Fintype U] (inj : Function.Injective p)
    (G : Links T (Nonroot r)) (conn : G.Connected)
    (root : U) (anchor : L.PrivateAnchor special C root) :
    Shell.Rims Actual (L.structureGraph special G sel order) (along (second special)) root := by
  refine ⟨exact_tree _ _ _ _ conn,card_edge,?_,?_,?_,?_⟩
  · intro u d h
    obtain ⟨i,k⟩ := L.short_socket_contact special sel order chart C count g p inj h
    exact False.elim k
  · intro d h
    obtain ⟨b,q,e,a⟩ := L.short_wall_contact special sel order chart C count g p inj
      (left_wall special sel) h
    cases b
    · simp [host] at e
      subst q
      exact a
    by_cases hp : q = special <;> simp [host,hp] at e
  · intro d h
    obtain ⟨b,q,e,a⟩ := L.short_wall_contact special sel order chart C count g p inj
      (right_wall special sel) h
    cases b
    · simp [host] at e
    simp [host] at e
    subst q
    exact a
  rintro c hc u z ⟨x,h,rfl⟩ ⟨y,k,e⟩
  obtain rfl := inj e
  rcases y with (x|x)|x
  · exact False.elim k
  · change L.coreUses special sel order C count c (.inr x) at h
    unfold coreUses shellUses at h
    rcases hc with rfl|rfl
    · rw [left_wall] at h
      exact anchor (some special) (.inl rfl) x h u k
    rw [right_wall] at h
    exact anchor none (.inr rfl) x h u k
  contradiction

end VertexDecision.Cap.Outline

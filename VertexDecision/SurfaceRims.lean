import VertexDecision.Reach
import VertexDecision.ShellEquiv

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Relation
open scoped Classical

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)
variable [Fintype P] [Fintype T]
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))

abbrev SurfaceV (V P B : Type) (sel : Nonroot r → Fin 3) := Walls.Vertex (UpperV V P sel) B

def shellUses (f : IndexF U P sel) :=
  Walls.uses (L.deck special sel order chart count C) C ((shellEquiv special sel).symm f)

def shellEdge := Walls.edge (L.deck special sel order chart count C) C

omit [Fintype P] [Fintype T] in
theorem slot_disk {d : UnitDisk P sel} {w : Option P} {x : UpperV V P sel}
    {f : DiskMap.Panel} (a : L.top special sel w x)
    (p : L.allUses special sel order chart (.inr (d,f)) x) :
    ∃ b q, host special b q = w ∧ d = along (if b then second q else first q) := by
  obtain ⟨q|q,_,rfl⟩ := p
  · rcases a with e|e|⟨b,p,k,h,e,t⟩
    · cases e
    · cases e
    · exact ⟨b,p,h,(Prod.mk.inj (Sum.inr.inj (Sum.inl.inj t))).2⟩
  · rcases a with e|e|⟨b,p,k,h,e,t⟩ <;> contradiction

variable (pos : SurfaceV V P B sel → V3)

def shellFace : IndexF U P sel → V3 → Prop :=
  FaceOn pos (L.shellUses special sel order chart C count)

theorem shell_shared (inj : Function.Injective pos) (f g : IndexF U P sel) (z : V3)
    (a : L.shellFace special sel order chart C count pos f z)
    (b : L.shellFace special sel order chart C count pos g z) :
    ∃ x, Walls.uses (L.deck special sel order chart count C) C ((shellEquiv special sel).symm f) x ∧
      Walls.uses (L.deck special sel order chart count C) C ((shellEquiv special sel).symm g) x := by
  obtain ⟨x,p,rfl⟩ := a
  obtain ⟨y,q,e⟩ := b
  obtain rfl := inj e
  exact ⟨_,p,q⟩

theorem contacts_wall (inj : Function.Injective pos) {c : Shell.Core U (SurfaceE P sel)}
    {d : UnitDisk P sel} {w : Option P}
    (lab : (shellEquiv special sel).symm (.inl c) = .inr (.inr w))
    (h : Shell.shared (L.shellFace special sel order chart C count pos) c d) :
    ∃ b q, host special b q = w ∧ d = along (if b then second q else first q) := by
  obtain ⟨f,z,a,m⟩ := h
  obtain ⟨x|x,v,k⟩ := L.shell_shared special sel order chart C count pos inj _ _ z a m
  · rw [lab] at v
    exact L.slot_disk special sel order chart (f := f) (x := x) v k
  · exact False.elim k

def PrivateAnchor (u : U) :=
  ∀ w, w = some special ∨ w = none → ∀ x, Walls.feet L.perm C.floor w x →
    ∀ j, C.plate j x → j = u

theorem mounts [Fintype U] (inj : Function.Injective pos)
    (G : Links T (Nonroot r)) (conn : G.Connected)
    (root : U) (anchor : L.PrivateAnchor special C root) :
    Shell.Rims (L.shellFace special sel order chart C count pos)
      (L.structureGraph special G sel order) (along (second special)) root := by
  refine ⟨exact_tree _ _ _ _ conn,card_edge,?_,?_,?_,?_⟩
  · rintro u d ⟨f,z,a,b⟩
    obtain ⟨x|x,h,k⟩ := L.shell_shared special sel order chart C count pos inj _ _ z a b
    · exact False.elim h
    · exact False.elim k
  · intro d h
    obtain ⟨b,p,e,g⟩ := L.contacts_wall special sel order chart C count pos inj
      (left_wall special sel) h
    cases b
    · simp [host] at e
      subst p
      exact g
    · by_cases hp : p = special <;> simp [host,hp] at e

  · intro d h
    obtain ⟨b,p,e,g⟩ := L.contacts_wall special sel order chart C count pos inj
      (right_wall special sel) h
    cases b
    · simp [host] at e
    · simp [host] at e
      subst p
      exact g
  · intro c hc u z a b
    obtain ⟨x|x,h,k⟩ := L.shell_shared special sel order chart C count pos inj _ _ z a b
    · exact False.elim k
    · rcases hc with rfl|rfl
      · rw [left_wall] at h
        exact anchor (some special) (.inl rfl) x h u k
      · rw [right_wall] at h
        exact anchor none (.inr rfl) x h u k

end VertexDecision.Cap.Outline

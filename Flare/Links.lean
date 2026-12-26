import Flare.Connectivity

noncomputable section

namespace Flare.Stack

open Sections Relation

variable {n : ℕ}

abbrev LinkNode (n : ℕ) := Sheet n ⊕ Slot n

def LinkVertex (o : Order n) (x : Slot n) : LinkNode n → Prop
  | .inl f => Uses o f x
  | .inr y => Adjoins o x y

def LinkEdge (o : Order n) (x : Slot n) : LinkNode n → LinkNode n → Prop
  | .inl f, .inr y | .inr y, .inl f => Uses o f x ∧ Adjoins o x y ∧ Uses o f y
  | _, _ => False

namespace Link

private abbrev Flag := Fin 3 ⊕ Panel
private abbrev Arm := Option Corner

private def active (x : Corner) : Flag → Prop
  | .inl i => rim x ∧ i ≠ index x
  | .inr f => x ∈ vertices f

private def valid (x : Corner) : Arm → Prop
  | none => rim x
  | some y => darts x y ∨ darts y x

private def incident : Flag → Arm → Prop
  | .inl _, none => True
  | .inl i, some y => rim y ∧ i ≠ index y
  | .inr _, none => False
  | .inr f, some y => y ∈ vertices f

private instance (x : Corner) (f : Flag) : Decidable (active x f) := by
  cases f <;> simp only [active] <;> infer_instance

private instance (x : Corner) (y : Arm) : Decidable (valid x y) := by
  cases y <;> simp only [valid] <;> infer_instance

private instance (a : Flag) (b : Arm) : Decidable (incident a b) := by
  cases a <;> cases b <;> simp only [incident] <;> infer_instance

private def joined (x : Corner) (a b : Flag) : Prop :=
  ∃ z, valid x z ∧ incident a z ∧ incident b z

private instance (x : Corner) (a b : Flag) : Decidable (joined x a b) := by
  unfold joined
  infer_instance

private theorem two_flags : ∀ x z, valid x z →
    ∃ a b, a ≠ b ∧ ∀ f, active x f ∧ incident f z ↔ f = a ∨ f = b := by decide

private theorem two_arms : ∀ x f, active x f →
    ∃ a b, a ≠ b ∧ ∀ z, valid x z ∧ incident f z ↔ z = a ∨ z = b := by decide

private theorem joined_two : ∀ x a b, active x a → active x b →
    ∃ c, active x c ∧ joined x a c ∧ joined x c b := by decide

private def sheet (o : Order n) (v : Vertex n) : Flag → Sheet n
  | .inl i => .inl (facet v (o v i))
  | .inr f => .inr (v,f)

private theorem injective_sheet (o : Order n) (v : Vertex n) : Function.Injective (sheet o v) := by
  intro a b h
  cases a <;> cases b <;> simp [sheet] at h ⊢
  · exact (o v).injective (facet_injective v h)
  · exact h

private theorem uses_sheet (o : Order n) (v : Vertex n) (x : Corner) (a : Flag) :
    Uses o (sheet o v a) (v,x) ↔ active x a := by
  cases a <;> simp [Uses,sheet,active,holds,inc_neighbor,facet_mem]

private theorem sheet_preimage (o : Order n) (v : Vertex n) (x : Corner)
    (g : Sheet n) (h : Uses o g (v,x)) : ∃ a, sheet o v a = g := by
  rcases g with f|⟨w,g⟩
  · obtain ⟨i,hi⟩ := (inc_iff f v).mp h.2.1
    exact ⟨.inl ((o v).symm i), by simp [sheet,hi]⟩
  · obtain ⟨rfl,_⟩ := h
    exact ⟨.inr g,rfl⟩

private structure Outer (o : Order n) (v : Vertex n) (x : Corner) where
  w : Vertex n
  y : Corner
  hy : rim y
  out : neighbor v (o v (index x)) = w
  back : neighbor w (o w (index y)) = v

private theorem outer_exists (o : Order n) (v : Vertex n) (x : Corner) :
    Nonempty (Outer o v x) := by
  let w := neighbor v (o v (index x))
  obtain ⟨j,hj⟩ := reverse_edge v w ⟨_, rfl⟩
  exact ⟨⟨w, tip ((o w).symm j), rim_tip _, rfl, by simpa using hj⟩⟩

namespace Outer

variable {o : Order n} {v : Vertex n} {x : Corner} (B : Outer o v x)

private def node : Arm → Slot n
  | none => (B.w,B.y)
  | some z => (v,z)

private theorem ne : B.w ≠ v := B.out ▸ neighbor_ne v _

private theorem injective_node : Function.Injective B.node := by
  intro a b h
  cases a <;> cases b <;> simp [node,B.ne,B.ne.symm] at h ⊢
  exact h

private theorem adjoins_node (z : Arm) :
    Adjoins o (v,x) (B.node z) ↔ valid x z := by
  cases z
  · simp [Adjoins,node,valid,B.ne.symm,B.hy,B.out,B.back]
  · simp [Adjoins,node,valid,neighbor_ne]

private theorem node_preimage (p : Slot n) (h : Adjoins o (v,x) p) : ∃ z, B.node z = p := by
  obtain ⟨w,y⟩ := p
  rcases h with ⟨e,_⟩|⟨_,hy,e,k⟩
  · exact ⟨some y, Prod.ext e rfl⟩
  · have he : B.w = w := B.out.symm.trans e
    subst w
    have hit : index B.y = index y :=
      (o B.w).injective (neighbor_injective _ (B.back.trans k.symm))
    refine ⟨none,Prod.ext rfl ?_⟩
    exact (tip_index _ B.hy).symm.trans ((congrArg tip hit).trans (tip_index _ hy))

private theorem incident_iff (f : Flag) (z : Arm) (hf : active x f) :
    Uses o (sheet o v f) (B.node z) ↔ incident f z := by
  cases z
  · cases f with
    | inl i =>
      have he := (uses_sheet o v x (.inl i)).mpr hf
      simp only [sheet,Uses,holds] at he
      rw [B.out] at he
      simp [node,sheet,Uses,holds,incident,B.hy,B.back,he.2.1,he.2.2]
    | inr _ => simp [Uses,node,sheet,incident,B.ne.symm]
  · cases f <;> exact uses_sheet o _ _ _

end Outer

private theorem transfer {α β : Type} (g : α → β) (hg : Function.Injective g)
    (p : α → Prop) (q : β → Prop) (match' : ∀ a, p a ↔ q (g a))
    (covers : ∀ b, q b → ∃ a, g a = b)
    (two : ∃ a b, a ≠ b ∧ ∀ x, p x ↔ x = a ∨ x = b) :
    ∃ a b, a ≠ b ∧ ∀ x, q x ↔ x = a ∨ x = b := by
  obtain ⟨a,b,ne,t⟩ := two
  refine ⟨g a,g b,fun he => ne (hg he), ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨z,rfl⟩ := covers x hx
    exact ((t z).mp ((match' z).mpr hx)).imp (congrArg g) (congrArg g)
  · rintro (rfl|rfl)
    · exact (match' a).mp ((t a).mpr (.inl rfl))
    · exact (match' b).mp ((t b).mpr (.inr rfl))

end Link

open Link

theorem edge_two (o : Order n) (x y : Slot n) (h : Adjoins o x y) :
    ∃ a b, a ≠ b ∧ ∀ f, Uses o f x ∧ Uses o f y ↔ f = a ∨ f = b := by
  obtain ⟨v,x⟩ := x
  obtain ⟨B⟩ := outer_exists o v x
  obtain ⟨z,rfl⟩ := B.node_preimage y h
  refine transfer (sheet o v) (injective_sheet o v) (fun a => active x a ∧ incident a z)
    _ ?_ (fun f hf => sheet_preimage o v x f hf.1) (two_flags _ _ ((B.adjoins_node z).mp h))
  intro a
  rw [uses_sheet]
  exact and_congr_right fun ha => (B.incident_iff a z ha).symm

theorem corner_two (o : Order n) (x : Slot n) (f : Sheet n) (h : Uses o f x) :
    ∃ a b, a ≠ b ∧ ∀ y, Adjoins o x y ∧ Uses o f y ↔ y = a ∨ y = b := by
  obtain ⟨v,x⟩ := x
  obtain ⟨B⟩ := outer_exists o v x
  obtain ⟨a,rfl⟩ := sheet_preimage o v x f h
  have ha := (uses_sheet o v x a).mp h
  refine transfer B.node B.injective_node (fun z => valid x z ∧ incident a z)
    _ ?_ (fun y hy => B.node_preimage y hy.1) (two_arms x a ha)
  intro z
  rw [B.adjoins_node,B.incident_iff a z ha]

namespace Link

private theorem across {o : Order n} {v : Vertex n} {x : Corner}
    (B : Outer o v x) {a b : Flag} (ha : active x a) (hb : active x b) (h : joined x a b) :
    ReflTransGen (LinkEdge o (v,x)) (.inl (sheet o v a)) (.inl (sheet o v b)) := by
  obtain ⟨z,hz,az,bz⟩ := h
  have hadj := (B.adjoins_node z).mpr hz
  have hstep : LinkEdge o (v,x) (.inl (sheet o v a)) (.inr (B.node z)) :=
    ⟨(uses_sheet o v x a).mpr ha,hadj,(B.incident_iff a z ha).mpr az⟩
  exact (ReflTransGen.single hstep).tail
    ⟨(uses_sheet o v x b).mpr hb,hadj,(B.incident_iff b z hb).mpr bz⟩

private theorem face_path (o : Order n) (x : Slot n) (f g : Sheet n)
    (hf : Uses o f x) (hg : Uses o g x) :
    ReflTransGen (LinkEdge o x) (.inl f) (.inl g) := by
  obtain ⟨v,x⟩ := x
  obtain ⟨B⟩ := outer_exists o v x
  obtain ⟨a,rfl⟩ := sheet_preimage o v x f hf
  obtain ⟨b,rfl⟩ := sheet_preimage o v x g hg
  have ha := (uses_sheet o v x a).mp hf
  have hb := (uses_sheet o v x b).mp hg
  obtain ⟨c,hc,ac,cb⟩ := joined_two x a b ha hb
  exact (across B ha hc ac).trans (across B hc hb cb)

private theorem to_face (o : Order n) (x : Slot n) (a : LinkNode n) (ha : LinkVertex o x a) :
    ∃ f, Uses o f x ∧ ReflTransGen (LinkEdge o x) a (.inl f) ∧
      ReflTransGen (LinkEdge o x) (.inl f) a := by
  cases a with
  | inl f => exact ⟨f,ha,.refl,.refl⟩
  | inr y =>
    obtain ⟨f,_,_,h⟩ := edge_two o x y ha
    obtain ⟨hf,hy⟩ := (h f).mpr (.inl rfl)
    exact ⟨f,hf,.single ⟨hf,ha,hy⟩,.single ⟨hf,ha,hy⟩⟩

end Link

theorem link_connected (o : Order n) (x : Slot n) (a b : LinkNode n)
    (ha : LinkVertex o x a) (hb : LinkVertex o x b) :
    ReflTransGen (LinkEdge o x) a b := by
  obtain ⟨f,hf,af,_⟩ := to_face o x a ha
  obtain ⟨g,hg,_,gb⟩ := to_face o x b hb
  exact (af.trans (face_path o x f g hf hg)).trans gb

theorem adjoins_irrefl (o : Order n) (x : Slot n) : ¬ Adjoins o x x := by
  have h : ∀ a, ¬ darts a a := by decide
  simp [Adjoins,h,neighbor_ne]

theorem adjoins_symm (o : Order n) (x y : Slot n) (h : Adjoins o x y) :
    Adjoins o y x := by
  rcases h with ⟨e,h⟩|⟨a,b,e,k⟩
  · exact .inl ⟨e.symm,h.symm⟩
  · exact .inr ⟨b,a,k,e⟩

end Flare.Stack

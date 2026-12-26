import Flare.Pattern
import Flare.Resilience

noncomputable section
namespace Flare.Stack
open Sections

variable {n : ℕ}

private theorem off_indices : ∀ i j k : Fin 3,
    i ≠ j → i ≠ k → j ≠ k → ∀ l, l ≠ k → l = i ∨ l = j := by decide

private theorem on_core_edge {o : Order n} {v w : Vertex n} {x : Corner} {f g : Facet n}
    (ne : f ≠ g) (hf : holds o f v x) (hg : holds o g v x) (a : Inc f w) (b : Inc g w) :
    w = v ∨ w = neighbor v (o v (index x)) := by
  obtain ⟨i,rfl⟩ := (inc_iff _ _).mp hf.2.1
  obtain ⟨j,rfl⟩ := (inc_iff _ _).mp hg.2.1
  have ij : i ≠ j := fun e => ne (congrArg (facet v) e)
  have ti := (inc_neighbor _ _ _).mp hf.2.2
  have tj := (inc_neighbor _ _ _).mp hg.2.2
  apply edge_unique
  intro l hl
  rcases off_indices i j _ ij ti tj l hl with rfl | rfl
  · exact a
  · exact b

private theorem core_next {o : Order n} {a b : Slot n} {f g : Facet n}
    (ne : f ≠ g) (diff : a ≠ b) (fa : Uses o (.inl f) a) (fb : Uses o (.inl f) b)
    (ga : Uses o (.inl g) a) (gb : Uses o (.inl g) b) :
    neighbor a.1 (o a.1 (index a.2)) = b.1 := by
  obtain ⟨v,x⟩ := a
  obtain ⟨w,y⟩ := b
  rcases on_core_edge ne fa ga fb.2.1 gb.2.1 with e | e
  · subst w
    have h := on_core_edge ne fa ga fb.2.2 gb.2.2
    have t := h.resolve_left (neighbor_ne _ _)
    have eq := (o v).injective (neighbor_injective _ t)
    exact (diff (Prod.ext rfl ((tip_index x fa.1).symm.trans
      ((congrArg tip eq.symm).trans (tip_index y fb.1))))).elim
  · exact e.symm

private def sectionAt : Sheet n → Option Panel
  | .inl _ => none
  | .inr (_,s) => some s

private def containsCorner : Option Panel → Corner → Prop
  | none, x => rim x
  | some s, x => x ∈ vertices s

private instance (s : Option Panel) (x : Corner) : Decidable (containsCorner s x) := by
  cases s <;> simp only [containsCorner] <;> infer_instance

private theorem sectionAt_mem {o : Order n} {v : Vertex n} {x : Corner}
    {f : Sheet n} (h : Uses o f (v,x)) : containsCorner (sectionAt f) x := by
  rcases f with f|⟨w,s⟩
  · exact h.1
  · exact h.2

set_option maxHeartbeats 1000000 in
private theorem panel_pair : ∀ s t x y, some s ≠ t → x ≠ y →
    x ∈ vertices s → y ∈ vertices s → containsCorner t x → containsCorner t y →
    (darts x y ∨ darts y x) ∧
    ∀ z ∈ vertices s, containsCorner t z → z = x ∨ z = y := by decide

private theorem panel_case {o : Order n} {a b : Slot n} {v : Vertex n} {s : Panel}
    {g : Sheet n} (ne : Sum.inr (v,s) ≠ g) (diff : a ≠ b)
    (fa : Uses o (.inr (v,s)) a) (fb : Uses o (.inr (v,s)) b)
    (ga : Uses o g a) (gb : Uses o g b) :
    Adjoins o a b ∧ ∀ c, Uses o (.inr (v,s)) c → Uses o g c → c = a ∨ c = b := by
  obtain ⟨u,x⟩ := a
  obtain ⟨w,y⟩ := b
  obtain ⟨rfl,hx⟩ := fa
  obtain ⟨rfl,hy⟩ := fb
  have nt : some s ≠ sectionAt g := by
    rcases g with f|⟨t,p⟩
    · exact nofun
    · intro e
      exact ne (congrArg Sum.inr (Prod.ext ga.1.symm (Option.some.inj e)))
  have xy : x ≠ y := fun e => diff (Prod.ext rfl e)
  obtain ⟨edge,lim⟩ := panel_pair s _ x y nt xy hx hy (sectionAt_mem ga) (sectionAt_mem gb)
  refine ⟨.inl ⟨rfl,edge⟩, ?_⟩
  rintro ⟨u,z⟩ ⟨rfl,hz⟩ gz
  rcases lim z hz (sectionAt_mem gz) with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

private theorem common_shape {o : Order n} {f g : Sheet n} {a b : Slot n}
    (ne : f ≠ g) (diff : a ≠ b)
    (fa : Uses o f a) (fb : Uses o f b) (ga : Uses o g a) (gb : Uses o g b) :
    Adjoins o a b ∧ ∀ c, Uses o f c → Uses o g c → c = a ∨ c = b := by
  rcases f with f|⟨v,s⟩
  · rcases g with g|⟨w,t⟩
    · have neq : f ≠ g := fun e => ne (congrArg Sum.inl e)
      have forward := core_next neq diff fa fb ga gb
      have back := core_next neq diff.symm fb fa gb ga
      refine ⟨.inr ⟨fa.1,fb.1,forward,back⟩, ?_⟩
      intro c fc gc
      by_cases ca : c = a
      · exact .inl ca
      by_cases cb : c = b
      · exact .inr cb
      have first := core_next neq ca fc fa gc ga
      have second := core_next neq cb fc fb gc gb
      exact (neighbor_ne _ _ (forward.trans (second.symm.trans first))).elim
    · obtain ⟨e,h⟩ := panel_case ne.symm diff ga gb fa fb
      exact ⟨e,fun c fc gc => h c gc fc⟩
  · exact panel_case ne diff fa fb ga gb

theorem common_edge (o : Order n) (f g : Sheet n) (a b : Slot n) (ne : f ≠ g)
    (diff : a ≠ b) : Uses o f a → Uses o f b → Uses o g a → Uses o g b → Adjoins o a b :=
  fun fa fb ga gb => (common_shape ne diff fa fb ga gb).1

theorem common_limit (o : Order n) (f g : Sheet n) (a b c : Slot n) (ne : f ≠ g)
    (diff : a ≠ b) :
    Uses o f a → Uses o f b → Uses o g a → Uses o g b → Uses o f c → Uses o g c →
    c = a ∨ c = b :=
  fun fa fb ga gb => (common_shape ne diff fa fb ga gb).2 c

theorem core_other (o : Order n) (f g : Facet n) (h : f ≠ g) :
    ∃ a, Uses o (.inl f) a ∧ ¬Uses o (.inl g) a := by
  obtain ⟨v,hv⟩ := facet_nonempty f
  obtain ⟨i,rfl⟩ := (inc_iff _ _).mp hv
  have slot (j : Fin 3) (e : i ≠ j) :
      Uses o (.inl (facet v i)) (v,tip ((o v).symm j)) := by
    simp [Uses,holds,hv,inc_neighbor,e]
  by_cases hg : Inc g v
  · obtain ⟨j,rfl⟩ := (inc_iff _ _).mp hg
    refine ⟨_,slot j (fun e => h (congrArg (facet v) e)),?_⟩
    simp [Uses,holds,inc_neighbor]
  · have aux : ∀ k : Fin 3, ∃ j, k ≠ j := by decide
    obtain ⟨j,e⟩ := aux i
    exact ⟨_,slot j e,fun a => hg a.2.1⟩

end Flare.Stack

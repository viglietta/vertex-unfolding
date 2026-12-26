import VertexDecision.DiskMap
import VertexDecision.Patch
import Mathlib.Data.Fintype.Sigma

noncomputable section
namespace VertexDecision.Flags
open Flare
open scoped Classical

variable {A B F V : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype V]

def mass (p : A → Prop) := Fintype.card {x : A // p x}

def size (p : F → V → Prop) := mass (fun z : F × V => p z.1 z.2)

theorem model (p : A → Prop) (f : B → A) (inj : Function.Injective f)
    (range : ∀ x, p x ↔ ∃ y, f y = x) : mass p = Fintype.card B := by
  have valid (y : B) : p (f y) := (range _).mpr ⟨y,rfl⟩
  let g : B → {x // p x} := fun y => ⟨f y,valid y⟩
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ e => inj (congrArg Subtype.val e),?_⟩
    rintro ⟨x,h⟩
    obtain ⟨y,rfl⟩ := (range _).mp h
    exact ⟨y,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective _ bij)).symm

theorem image (p : A → Prop) (q : B → Prop) (f : B → A) (inj : Function.Injective f)
    (range : ∀ x, p x ↔ ∃ y, q y ∧ f y = x) : mass p = mass q := by
  apply model p (fun y : {z // q z} => f y.val)
  · exact fun _ _ h => Subtype.ext (inj h)
  · intro x
    rw [range]
    exact ⟨fun ⟨y,h,e⟩ => ⟨⟨y,h⟩,e⟩,fun ⟨y,e⟩ => ⟨_,y.property,e⟩⟩

theorem index (p : F → V → Prop) : size p = ∑ i, mass (p i) := by
  have h : size p = Fintype.card (Σ i : F, {x // p i x}) := by
    apply model _ (fun y : (Σ i : F, {x // p i x}) => (y.1,y.2.val))
    · rintro ⟨i,⟨x,h⟩⟩ ⟨j,⟨y,g⟩⟩ e
      change (i,x) = (j,y) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rfl
    · rintro ⟨i,x⟩
      constructor
      · exact fun h => ⟨⟨i,⟨x,h⟩⟩,rfl⟩
      · rintro ⟨⟨j,⟨y,h⟩⟩,e⟩
        change (j,y) = (i,x) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact h
  rw [h,Fintype.card_sigma]
  rfl

theorem split (p : A ⊕ B → V → Prop) :
    size p = size (fun a => p (.inl a)) + size (fun b => p (.inr b)) := by
  simp only [index,Fintype.sum_sum_type]

theorem flip (p : A → B → Prop) : size p = size (fun y x => p x y) := by
  apply image _ _ Prod.swap (fun _ _ h => Prod.swap_injective h)
  rintro ⟨a,b⟩
  constructor
  · exact fun h => ⟨(b,a),h,rfl⟩
  · rintro ⟨⟨y,x⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact h

theorem split_right (p : V → A ⊕ B → Prop) :
    size p = size (fun i a => p i (.inl a)) + size (fun i b => p i (.inr b)) := by
  rw [flip p,split,flip,flip (fun b x => p x (.inr b))]

theorem empty (p : A → Prop) (h : ∀ x, ¬ p x) : mass p = 0 := by
  have : IsEmpty {x // p x} := ⟨fun z => h _ z.property⟩
  exact Fintype.card_eq_zero

theorem two (p : A → Prop) (h : ExactlyTwo p) : mass p = 2 := by
  obtain ⟨x,y,ne,e⟩ := h
  have r : mass p = Fintype.card Bool := by
    apply model p (fun b => if b then y else x)
    · intro i j
      cases i <;> cases j <;> simp [ne,ne.symm]
    · intro z
      simp [e,eq_comm]
  exact r.trans Fintype.card_bool

theorem twice (p : A → Prop) (q : A → B → Prop)
    (h : ∀ x, p x → ExactlyTwo (q x)) (back : ∀ x y, q x y → p x) :
    size q = mass p * 2 := by
  let r := fun i : {x // p x} => q i.val
  have ident : size q = size r := by
    apply image _ _ (fun z => (z.1.val,z.2))
    · intro x y e
      exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2
    · rintro ⟨x,y⟩
      constructor
      · exact fun k => ⟨(⟨x,back x y k⟩,y),k,rfl⟩
      · rintro ⟨⟨⟨u,hu⟩,v⟩,k,e⟩
        change (u,v) = (x,y) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact k
  rw [ident,index]
  have c (i : {x // p x}) : mass (r i) = 2 := two _ (h _ i.property)
  simp only [c,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rfl

theorem darts (inc : F → V → Prop) (adj : V → V → Prop)
    (faces : ∀ x y, adj x y → ExactlyTwo (fun f => inc f x ∧ inc f y))
    (twoSides : ∀ x f, inc f x → ExactlyTwo (fun y => adj x y ∧ inc f y)) :
    Fintype.card {z : V × V // adj z.1 z.2} = size inc := by
  let P (z : V × V) (f : F) := adj z.1 z.2 ∧ inc f z.1 ∧ inc f z.2
  let Q (z : F × V) (y : V) := inc z.1 z.2 ∧ adj z.2 y ∧ inc z.1 y
  have hp : size P = size adj * 2 := by
    apply twice (fun z : V × V => adj z.1 z.2) P _ (fun _ _ h => h.1)
    intro z e
    simpa only [P,e,true_and] using faces _ _ e
  have hq : size Q = size inc * 2 := by
    apply twice (fun z : F × V => inc z.1 z.2) Q _ (fun _ _ h => h.1)
    intro z e
    simpa only [Q,e,true_and] using twoSides _ _ e
  have eq : size P = size Q := by
    apply image _ _ (fun z => ((z.1.2,z.2),z.1.1))
    · rintro ⟨⟨a,x⟩,y⟩ ⟨⟨b,w⟩,v⟩ h
      simp at h ⊢
      grind
    · rintro ⟨⟨x,y⟩,a⟩
      constructor
      · exact fun h => ⟨((a,x),y),⟨h.2.1,h.1,h.2.2⟩,rfl⟩
      · rintro ⟨⟨⟨b,u⟩,v⟩,h,e⟩
        change ((u,v),b) = ((x,y),a) at e
        obtain ⟨g,rfl⟩ := Prod.mk.inj e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
        exact ⟨h.2.1,h.1,h.2.2⟩
  change size adj = _
  omega

theorem none (p : A → B → Prop) (h : ∀ x y, ¬ p x y) : size p = 0 :=
  empty _ (fun _ => h _ _)

theorem reindex (p : A → V → Prop) (e : B ≃ A) : size (p ∘ e) = size p := by
  rw [index,index]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem product (p : A × F → V → Prop) (k : ℕ)
    (h : ∀ i, size (fun j => p (i,j)) = k) : size p = Fintype.card A * k := by
  rw [index,Fintype.sum_prod_type]
  have c (i : A) : ∑ j, mass (p (i,j)) = k := (index (fun j => p (i,j))).symm.trans (h i)
  simp [c]

theorem list (p : V → Prop) (v : List V) (inj : v.Nodup) (eq : ∀ x, p x ↔ x ∈ v) :
    mass p = v.length := by
  rw [← Fintype.card_fin v.length]
  apply model p v.get (List.nodup_iff_injective_get.mp inj)
  exact fun x => (eq x).trans List.mem_iff_get

theorem patch :
    size (fun k x => x ∈ Cap.Patch.cycle k) = 36 := by
  rw [index]
  have c (k) : mass (fun x => x ∈ Cap.Patch.cycle k) = (Cap.Patch.cycle k).length :=
    list _ _ (Cap.Patch.cycle_simple k).1 (fun _ => Iff.rfl)
  simp only [c]
  decide

theorem disk : size DiskMap.has = 171 := by
  rw [index]
  have c (k) : mass (DiskMap.has k) = (DiskMap.cycle k).length :=
    list _ _ (DiskMap.simple k).1 (fun x => (DiskMap.cycle_has k x).symm)
  simp only [c]
  decide

theorem map (p : F → A → Prop) (q : F → B → Prop) (f : F → B → A)
    (inj : ∀ i, Function.Injective (f i))
    (h : ∀ i x, p i x ↔ ∃ y, q i y ∧ f i y = x) : size p = size q := by
  rw [index,index]
  exact Finset.sum_congr rfl (fun i _ => image _ _ (f i) (inj i) (h i))

theorem transpose (p : A × B → V → Prop) :
    size p = size (fun z : B × A => p z.swap) := (reindex p (Equiv.prodComm B A)).symm

theorem disjoint (p q : A → V → Prop) (diff : ∀ x y, p x y → ¬ q x y) :
    size (fun x y => p x y ∨ q x y) = size p + size q := by
  let s := Sum.elim p q
  have equal : size (fun x y => p x y ∨ q x y) = size s := by
    apply model _ (fun z : {t : (A ⊕ A) × V // s t.1 t.2} =>
      (Sum.elim id id z.val.1,z.val.2))
    · rintro ⟨⟨x|x,y⟩,u⟩ ⟨⟨a|a,b⟩,v⟩ e <;> change (x,y) = (a,b) at e <;>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      · rfl
      · exact (diff x y u v).elim
      · exact (diff x y v u).elim
      · rfl
    · rintro ⟨x,y⟩
      constructor
      · rintro (e|e)
        · exact ⟨⟨(.inl x,y),e⟩,rfl⟩
        · exact ⟨⟨(.inr x,y),e⟩,rfl⟩
      · rintro ⟨⟨⟨a|a,b⟩,v⟩,e⟩ <;> change (a,b) = (x,y) at e <;>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        · exact .inl v
        · exact .inr v
  rw [equal,split]
  rfl

end VertexDecision.Flags

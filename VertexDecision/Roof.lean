import VertexDecision.Outline

noncomputable section
namespace VertexDecision.Cap
open Relation
open scoped Classical

abbrev High (T P : Type) := Fin 3 × Old T P
abbrev Corner (V T P : Type) := V ⊕ High T P

structure Triangle (V T P : Type) where
  a : High T P
  b : High T P
  c : Corner V T P

variable {V T P : Type}

def Triangle.Proper (τ : Triangle V T P) : Prop :=
  τ.a ≠ τ.b ∧ τ.c ≠ .inr τ.a ∧ τ.c ≠ .inr τ.b

def Triangle.order (τ : Triangle V T P) (b : Bool) : Triangle V T P :=
  if b then ⟨τ.b,τ.a,τ.c⟩ else τ

theorem Triangle.Proper.order {τ : Triangle V T P} (h : τ.Proper) (b : Bool) :
    (τ.order b).Proper := by
  cases b
  · exact h
  · exact ⟨h.1.symm,h.2.2,h.2.1⟩

def hub (s : Side T) : High T P := (s.1,interior s.2)

theorem hub_inj : Function.Injective (hub : Side T → High T P) := by
  rintro ⟨a,t⟩ ⟨b,u⟩ h
  simpa [hub,interior] using h

def slot (b : Bool) (p : P) (i : Fin 3) : High T P :=
  (i, if b then second p else first p)

theorem hub_slot (s : Side T) (b : Bool) (p : P) (i : Fin 3) :
    (hub s : High T P) ≠ slot b p i := by
  cases b <;> simp [hub,slot,interior,first,second]

namespace Outline
variable (L : Outline V T P) (special : P)

def sector (s : Side T) : Triangle V T P :=
  ⟨hub (prev s),hub s,.inl (L.base s)⟩

def flip (s : Side T) : Triangle V T P :=
  ⟨hub s,hub (L.mate s),.inl (L.base s)⟩

def host (b : Bool) (p : P) : Option P :=
  if b = true ∧ p = special then none else some p

def last : Option P → Bool × P
  | none => (true,special)
  | some p => (decide (p ≠ special),p)

theorem host_last (w : Option P) : host special (last special w).1 (last special w).2 = w := by
  cases w with
  | none => simp [host,last]
  | some p => by_cases h : p = special <;> simp [host,last,h]

def exitFan (w : Option P) : Triangle V T P :=
  let z := last special w
  ⟨hub (L.wall w),slot z.1 z.2 2,.inl (L.base (turn (L.wall w)))⟩

def entryFan (b : Bool) (p : P) : Triangle V T P :=
  let s := L.wall (host special b p)
  if b = true ∧ p ≠ special then ⟨slot false p 2,slot true p 0,.inr (hub s)⟩
  else ⟨hub s,slot b p 0,.inl (L.base s)⟩

def notch (i : Fin 3) (b : Bool) (p : P) : Triangle V T P :=
  let u := hub (L.wall (host special b p))
  match i with
  | 0 => L.entryFan special b p
  | 1 => ⟨slot b p 0,slot b p 1,.inr u⟩
  | 2 => ⟨slot b p 1,slot b p 2,.inr u⟩

def joint (s : Side T) : Triangle V T P :=
  if h : L.mate s = s then L.exitFan special (Classical.choose ((L.fixed s).mp h))
  else L.flip s

def roof : Raw T P → Triangle V T P
  | .inl s => L.sector s
  | .inr (.inl s) => L.joint special s
  | .inr (.inr (i,b,p)) => L.notch special i b p

theorem roof_wall (w : Option P) :
    L.roof special (.inr (.inl (L.wall w))) = L.exitFan special w := by
  let e := (L.fixed _).mp (L.anchored w)
  have h : Classical.choose e = w := L.wall_injective (Classical.choose_spec e)
  rw [roof,joint,dite_eq_left (L.anchored w)]
  exact congrArg (L.exitFan special) h

theorem roof_flip {s : Side T} (h : L.mate s ≠ s) :
    L.roof special (.inr (.inl s)) = L.flip s := by
  rw [roof,joint,dite_eq_right h]

theorem roof_start (p : P) :
    L.roof special (.inr (.inr (0,false,p))) =
      ⟨hub (L.wall (some p)), slot false p 0, .inl (L.base (L.wall (some p)))⟩ := by
  simp [roof,notch,entryFan,host]

theorem roof_proper (i : Raw T P) : (L.roof special i).Proper := by
  rcases i with s|s|⟨i,b,p⟩
  · have ne : prev s ≠ s := by
      intro h
      exact turn_ne s ((congrArg turn h).symm.trans (turn_prev s))
    exact ⟨hub_inj.ne ne,by simp [roof,sector],by simp [roof,sector]⟩
  · by_cases h : L.mate s = s
    · obtain ⟨w,rfl⟩ := (L.fixed _).mp h
      rw [L.roof_wall]
      exact ⟨hub_slot _ _ _ _,by simp [exitFan],by simp [exitFan]⟩
    · rw [L.roof_flip special h]
      exact ⟨hub_inj.ne (Ne.symm h),by simp [flip],by simp [flip]⟩
  · have notEq (x : Fin 3) (y : Fin 3) (h : x ≠ y) (b c : Bool) :
        (slot b p x : High T P) ≠ slot c p y := fun eq => h (congrArg Prod.fst eq)
    have hi : i = 0 ∨ i = 1 ∨ i = 2 :=
      (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases hi with rfl | rfl | rfl
    · change (L.entryFan special b p).Proper
      unfold entryFan
      dsimp only
      split
      · exact ⟨notEq _ _ (by decide) _ _, Sum.inr_injective.ne (hub_slot _ _ _ _),
          Sum.inr_injective.ne (hub_slot _ _ _ _)⟩
      · exact ⟨hub_slot _ _ _ _,by simp,by simp⟩
    · exact ⟨notEq _ _ (by decide) _ _, Sum.inr_injective.ne (hub_slot _ _ _ _),
          Sum.inr_injective.ne (hub_slot _ _ _ _)⟩
    · exact ⟨notEq _ _ (by decide) _ _, Sum.inr_injective.ne (hub_slot _ _ _ _),
          Sum.inr_injective.ne (hub_slot _ _ _ _)⟩

variable {r : T} (G : Links T (Nonroot r)) (sel : Nonroot r → Fin 3)

def pick (p : P) : T := (L.wall (some p)).2

def Hits : Prop :=
  ∀ e, G.right e = e.val ∧ L.across (G.left e) e.val (sel e)

def tag : Join r P → Side T
  | .inl e => (sel e,e.val)
  | .inr p => L.wall (some p)

def remote : Join r P → High T P
  | .inl e => hub (L.mate (sel e,e.val))
  | .inr p => slot false p 0

theorem chosen_triangle (h : L.Hits G sel) (i : Join r P) :
    L.roof special (chosen sel i) =
      ⟨hub (L.tag sel i),L.remote sel i,.inl (L.base (L.tag sel i))⟩ := by
  rcases i with e|p
  · exact L.roof_flip special (h e).2.1
  · exact L.roof_start special p

theorem tag_injective (h : L.Hits G sel) : Function.Injective (L.tag sel) := by
  have distinct (e : Nonroot r) (p : P) : (sel e,e.val) ≠ L.wall (some p) :=
    fun eq => (h e).2.1 ((L.fixed _).mpr ⟨_,eq.symm⟩)
  rintro (e | p) (f | q) eq
  · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.snd eq))
  · exact (distinct e q eq).elim
  · exact (distinct f p eq.symm).elim
  · exact congrArg Sum.inr (Option.some.inj (L.wall_injective eq))

theorem remote_injective : Function.Injective (L.remote sel) := by
  rintro (e | p) (f | q) eq
  · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.snd (L.reverse.injective (hub_inj eq))))
  · exact (hub_slot _ false q 0 eq).elim
  · exact (hub_slot _ false p 0 eq.symm).elim
  · simpa [remote,slot,first] using eq

theorem disjoint (h : L.Hits G sel) (tree : G.Tree) (i j : Join r P) :
    (hub (L.tag sel i) : High T P) ≠ L.remote sel j := by
  rcases j with e|p
  · intro hEq
    have eq : L.tag sel i = L.mate (sel e,e.val) := hub_inj hEq
    rcases i with f|q
    · change (sel f,f.val) = _ at eq
      apply tree_oriented G tree f e
      · rw [(h e).1, ← (h f).2.2,eq,L.reverse]
      · rw [(h f).1, ← (h e).2.2,← eq]
    · exact L.mate_free (h e).2.1 ((L.fixed _).mpr ⟨_,eq⟩)
  · exact hub_slot _ _ _ _

theorem intact_distinct (h : L.Hits G sel) (tree : G.Tree) :
    Function.Injective (fun i : Bool × Join r P =>
      let τ := L.roof special (chosen sel i.2)
      if i.1 then τ.a else τ.b) := by
  rintro ⟨b,i⟩ ⟨d,j⟩ eq
  dsimp only at eq
  rw [L.chosen_triangle special G sel h i,L.chosen_triangle special G sel h j] at eq
  cases b <;> cases d
  · exact Prod.ext rfl (L.remote_injective sel eq)
  · exact (L.disjoint G sel h tree j i eq.symm).elim
  · exact (L.disjoint G sel h tree i j eq).elim
  · exact Prod.ext rfl (L.tag_injective G sel h (hub_inj eq))

def arranged (order : Ordinary P sel → Bool) (i : Ordinary P sel) : Triangle V T P :=
  (L.roof special i.val).order (order i)

def A (order : Ordinary P sel → Bool) (i : Ordinary P sel) : Old T P :=
  (L.arranged special sel order i).a.2

def B (order : Ordinary P sel → Bool) (i : Ordinary P sel) : Old T P :=
  (L.arranged special sel order i).b.2

def structureGraph (order : Ordinary P sel → Bool) :=
  net G L.pick (L.A special sel order) (L.B special sel order)

theorem intact_incidence (h : L.Hits G sel) (order : Ordinary P sel → Bool) (i : Join r P) :
    let τ := L.roof special (chosen sel i)
    (L.structureGraph special G sel order).Adj (along τ.a.2) (along τ.b.2) := by
  let H := L.structureGraph special G sel order
  have record := connections G L.pick (L.A special sel order) (L.B special sel order)
  dsimp only
  rw [L.chosen_triangle special G sel h i]
  rcases i with e|p
  · change H.Adj (along (interior e.val)) (along (interior (L.mate (sel e,e.val)).2))
    rw [(h e).2.2, ← (h e).1]
    exact ⟨along (interior e),.inr ⟨rfl,rfl⟩⟩
  · exact (record.2.1 p).1

variable [Fintype T] [Fintype P]

theorem generate (count : Fintype.card T + 2 = Fintype.card (Option P)) :
    ∃ (G : Links T (Nonroot L.root)) (sel : Nonroot L.root → Fin 3),
      G.Tree ∧ L.Hits G sel ∧
      (∀ i, (L.roof special i).Proper) ∧
      Function.Injective (chosen (P := P) sel) ∧
      Function.Injective (fun i : Bool × Join L.root P =>
        let τ := L.roof special (chosen sel i.2)
        if i.1 then τ.a else τ.b) ∧
      Fintype.card (Ordinary P sel) + 14 = 10 * Fintype.card (Option P) ∧
      Fintype.card (Disk T P (Ordinary P sel)) + 74 = 53 * Fintype.card (Option P) ∧
      Fintype.card (Filler L.root P (Ordinary P sel)) = Fintype.card (Disk T P (Ordinary P sel)) ∧
      ∀ order : Ordinary P sel → Bool, let H := L.structureGraph special G sel order
        H.Tree ∧
        (∀ j, let τ := L.roof special (chosen sel j)
              H.Adj (along τ.a.2) (along τ.b.2)) ∧
        (∀ p, H.Adj (along (first p)) (along (second p))) ∧
        (∀ i, let τ := L.arranged special sel order i
              τ.Proper ∧
              H.Adj (along τ.a.2) (xMark i) ∧ H.Adj (along τ.b.2) (zMark i) ∧
              H.Adj (along τ.a.2) (uMark i) ∧ H.Adj (vMark i) (uMark i) ∧ H.Adj (yMark i) (zMark i)) ∧
        ∀ d, let K := H.erase (along (second special))
          ReflTransGen K.Adj (along (first special)) d ↔
            ¬ReflTransGen K.Adj (along (second special)) d := by
  obtain ⟨G,sel,tree,h,inj,_,same,all⟩ :=
    closure (r := L.root) L.pick L.across (L.dual_connected count) special
  have walls : Fintype.card P + 1 = Fintype.card (Option P) := (Fintype.card_option).symm
  obtain ⟨_,_,oc,dc,_⟩ := reduced_cap sel walls count
  refine ⟨G,sel,tree,h,L.roof_proper special,inj,L.intact_distinct special G sel h tree,
    oc,dc,same,?_⟩
  intro order
  have cn := connections G L.pick (L.A special sel order) (L.B special sel order)
  obtain ⟨t,split⟩ := all (L.A special sel order) (L.B special sel order)
  exact ⟨t,L.intact_incidence special G sel h order,fun p => (cn.2.1 p).2,
    fun i => ⟨(L.roof_proper special _).order _,cn.2.2 i⟩,split⟩

end Outline
end VertexDecision.Cap

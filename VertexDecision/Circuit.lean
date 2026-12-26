import VertexDecision.Quadratic

namespace VertexDecision.RealSystem

class Enumeration (α : Type) [Fintype α] where
  eq : DecidableEq α
  names : List α
  full : ∀ x, x ∈ names
  length : names.length = Fintype.card α

namespace Enumeration

instance : Enumeration Empty := ⟨inferInstance,[],(by intro x; cases x),by simp⟩
instance : Enumeration Unit := ⟨inferInstance,[()],by simp,by simp⟩
instance (n : ℕ) : Enumeration (Fin n) :=
  ⟨inferInstance,List.finRange n,by simp,by simp⟩

variable {α β : Type} [Fintype α] [Fintype β] [a : Enumeration α] [b : Enumeration β]

instance : Enumeration (Option α) where
  eq := by letI := a.eq; infer_instance
  names := none :: a.names.map some
  full := by
    rintro (_|x)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,a.full x,rfl⟩)
  length := by rw [List.length_cons,List.length_map,a.length,Fintype.card_option]

instance : Enumeration (α ⊕ β) where
  eq := by letI := a.eq; letI := b.eq; infer_instance
  names := a.names.map Sum.inl ++ b.names.map Sum.inr
  full := by
    rintro (x|x)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,a.full x,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨x,b.full x,rfl⟩)
  length := by rw [List.length_append,List.length_map,List.length_map,a.length,b.length,Fintype.card_sum]

end Enumeration

structure Circuit (A : Type) where
  Var : Type
  inst : Fintype Var
  en : @Enumeration Var inst
  rows : List (Gate (A ⊕ Var))
  out : A ⊕ Var

attribute [instance] Circuit.inst Circuit.en

namespace Circuit

variable {A : Type} (c d : Circuit A)

def cost := Fintype.card c.Var + c.rows.length

def Run (x : A → ℝ) (y : ℝ) := ∃ w : c.Var → ℝ,
  Solves c.rows (Sum.elim x w) ∧ Sum.elim x w c.out = y

def var (i : A) : Circuit A := ⟨Empty,inferInstance,inferInstance,[],.inl i⟩
def one : Circuit A := ⟨Unit,inferInstance,inferInstance,[.one (.inr ())],.inr ()⟩
def zero : Circuit A := ⟨Unit,inferInstance,inferInstance,[.add (.inr ()) (.inr ()) (.inr ())],.inr ()⟩
def choose : Circuit A := ⟨Unit,inferInstance,inferInstance,[],.inr ()⟩

variable {x : A → ℝ} {y : ℝ}

@[simp] theorem var_run (i : A) : (var i).Run x y ↔ x i = y := by
  constructor
  · rintro ⟨_,_,e⟩; exact e
  · exact fun h => ⟨Empty.elim,by intro g e; exact (List.not_mem_nil e).elim,h⟩

@[simp] theorem one_run : one.Run x y ↔ (1:ℝ) = y := by
  constructor
  · rintro ⟨w,s,e⟩
    have z : w () = 1 := s (.one (.inr ())) (List.mem_cons_self)
    exact z.symm.trans e
  · exact fun h => ⟨fun _ => 1,by intro g e; rcases List.mem_singleton.mp e with rfl; rfl,h⟩

@[simp] theorem zero_run : zero.Run x y ↔ (0:ℝ) = y := by
  constructor
  · rintro ⟨w,s,e⟩
    have z : w () + w () = w () := s (.add (.inr ()) (.inr ()) (.inr ())) (List.mem_cons_self)
    change w () = y at e
    linarith
  · exact fun h => ⟨fun _ => 0,by intro g e; rcases List.mem_singleton.mp e with rfl; exact zero_add _,h⟩

@[simp] theorem choose_run : choose.Run x y := ⟨fun _ => y,by intro g e; exact (List.not_mem_nil e).elim,rfl⟩

inductive Op
  | add | sub | mul

def Op.rel {V : Type} (i j k : V) : Op → Gate V
  | .add => .add i j k
  | .sub => .add k j i
  | .mul => .mul i j k

noncomputable def Op.eval (a b : ℝ) : Op → ℝ
  | .add => a+b
  | .sub => a-b
  | .mul => a*b

theorem Op.ok {V : Type} (o : Op) (w : V → ℝ) (i j k : V) :
    (o.rel i j k).holds w ↔ o.eval (w i) (w j) = w k := by
  cases o with
  | add | mul => rfl
  | sub => simp only [Op.rel,Gate.holds,Op.eval]; constructor <;> intro e <;> linarith

def unary (o : Op) : Circuit A :=
  let f := Sum.map (id : A → A) (@some c.Var)
  ⟨Option c.Var,inferInstance,inferInstance, o.rel (f c.out) (f c.out) (.inr none) ::
      c.rows.map (Gate.rename f),.inr none⟩

theorem unary_run (o : Op) : (c.unary o).Run x y ↔ ∃ a, c.Run x a ∧ o.eval a a = y := by
  let f := Sum.map (id : A → A) (@some c.Var)
  have comp (w : Option c.Var → ℝ) :
      Sum.elim x w ∘ f = Sum.elim x (w ∘ some) := by funext i; cases i <;> rfl
  have iff (w : Option c.Var → ℝ) :
      Solves (c.unary o).rows (Sum.elim x w) ↔
        o.eval (Sum.elim x (w ∘ some) c.out) (Sum.elim x (w ∘ some) c.out) = w none ∧
        Solves c.rows (Sum.elim x (w ∘ some)) := by
    change (∀ g ∈ o.rel (f c.out) (f c.out) (.inr none) :: c.rows.map (Gate.rename f),
      g.holds (Sum.elim x w)) ↔ _
    rw [List.forall_mem_cons,o.ok]
    rw [← comp]
    exact and_congr Iff.rfl (rename_iff _ _ _)
  constructor
  · rintro ⟨w,h,rfl⟩
    obtain ⟨a,b⟩ := (iff w).mp h
    exact ⟨_,⟨_,b,rfl⟩,a⟩
  · rintro ⟨_,⟨w,h,rfl⟩,rfl⟩
    let z := o.eval (Sum.elim x w c.out) (Sum.elim x w c.out)
    exact ⟨fun i => i.elim z w,(iff _).mpr ⟨rfl,h⟩,rfl⟩

def left : A ⊕ c.Var → A ⊕ Option (c.Var ⊕ d.Var) :=
  Sum.map id (some ∘ Sum.inl)

def right : A ⊕ d.Var → A ⊕ Option (c.Var ⊕ d.Var) :=
  Sum.map id (some ∘ Sum.inr)

def binary (o : Op) : Circuit A :=
  ⟨Option (c.Var ⊕ d.Var),inferInstance,inferInstance,
    o.rel (left c d c.out) (right c d d.out) (.inr none) ::
      (c.rows.map (Gate.rename (left c d)) ++ d.rows.map (Gate.rename (right c d))),.inr none⟩

theorem binary_run (o : Op) :
    (c.binary d o).Run x y ↔ ∃ a b, c.Run x a ∧ d.Run x b ∧ o.eval a b = y := by
  let a := fun w : Option (c.Var ⊕ d.Var) → ℝ => w ∘ some ∘ Sum.inl
  let b := fun w : Option (c.Var ⊕ d.Var) → ℝ => w ∘ some ∘ Sum.inr
  have iff (w : Option (c.Var ⊕ d.Var) → ℝ) :
      Solves (c.binary d o).rows (Sum.elim x w) ↔
        o.eval (Sum.elim x (a w) c.out) (Sum.elim x (b w) d.out) = w none ∧
        Solves c.rows (Sum.elim x (a w)) ∧ Solves d.rows (Sum.elim x (b w)) := by
    have la : Sum.elim x (a w) = Sum.elim x w ∘ left c d := by funext i; cases i <;> rfl
    have rb : Sum.elim x (b w) = Sum.elim x w ∘ right c d := by funext i; cases i <;> rfl
    rw [la,rb]
    change (∀ g ∈ o.rel (left c d c.out) (right c d d.out) (.inr none) ::
      (c.rows.map (Gate.rename (left c d)) ++ d.rows.map (Gate.rename (right c d))),
      g.holds (Sum.elim x w)) ↔ _
    rw [List.forall_mem_cons,o.ok]
    exact and_congr Iff.rfl ((join_iff _ _ _).trans
      (and_congr (rename_iff _ _ _) (rename_iff _ _ _)))
  constructor
  · rintro ⟨w,h,rfl⟩
    obtain ⟨k,l,r⟩ := (iff w).mp h
    exact ⟨_,_,⟨_,l,rfl⟩,⟨_,r,rfl⟩,k⟩
  · rintro ⟨_,_,⟨u,h,rfl⟩,⟨v,k,rfl⟩,rfl⟩
    let z := o.eval (Sum.elim x u c.out) (Sum.elim x v d.out)
    exact ⟨fun i => i.elim z (Sum.elim u v),(iff _).mpr ⟨rfl,h,k⟩,rfl⟩

theorem unary_cost (o : Op) : (c.unary o).cost = c.cost + 2 := by
  dsimp only [cost,unary]
  rw [Fintype.card_option,List.length_cons,List.length_map]
  omega

theorem binary_cost (o : Op) : (c.binary d o).cost = c.cost + d.cost + 2 := by
  dsimp only [cost,binary]
  rw [Fintype.card_option,Fintype.card_sum,List.length_cons,List.length_append,List.length_map,List.length_map]
  omega

def system := Gate.add c.out c.out c.out :: c.rows

theorem system_iff : (∃ w, Solves c.system w) ↔ ∃ x, c.Run x 0 := by
  constructor
  · rintro ⟨w,h⟩
    have j : w c.out + w c.out = w c.out := h _ List.mem_cons_self
    have q : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext i; cases i <;> rfl
    refine ⟨w ∘ Sum.inl,w ∘ Sum.inr,?_,?_⟩
    · rw [q]; exact fun _ e => h _ (List.mem_cons_of_mem _ e)
    · rw [q]; linarith
  · rintro ⟨x,w,h,e⟩
    refine ⟨Sum.elim x w,?_⟩
    unfold Solves system
    rw [List.forall_mem_cons]
    exact ⟨by simp [Gate.holds,e],h⟩

end Circuit
end VertexDecision.RealSystem

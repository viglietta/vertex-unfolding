import VertexDecision.Upper
import VertexDecision.Noncrossing

namespace VertexDecision.ETR
variable {A B : Type} (ι : A → B)

def Term.mapVars : Term A → Term B
  | .var x => .var (ι x)
  | .int i => .int i
  | .add x y => .add (mapVars x) (mapVars y)
  | .sub x y => .sub (mapVars x) (mapVars y)
  | .mul x y => .mul (mapVars x) (mapVars y)

def Formula.mapVars : Formula A → Formula B
  | .const b => .const b
  | .eq x y => .eq (x.mapVars ι) (y.mapVars ι)
  | .le x y => .le (x.mapVars ι) (y.mapVars ι)
  | .lt x y => .lt (x.mapVars ι) (y.mapVars ι)
  | .and p q => .and (mapVars p) (mapVars q)
  | .or p q => .or (mapVars p) (mapVars q)

theorem Term.eval_mapVars (t : Term A) (w : B → ℝ) :
    (t.mapVars ι).eval w = t.eval (w ∘ ι) := by
  induction t <;> simp_all [mapVars,eval]

theorem Term.mapVars_preserve (t : Term A) (n : ℕ) :
    (t.mapVars ι).degree = t.degree ∧ (t.mapVars ι).size = t.size ∧
    ((t.mapVars ι).bounded n ↔ t.bounded n) := by
  induction t <;> simp_all [mapVars,degree,size,bounded]

theorem Formula.eval_mapVars (t : Formula A) (w : B → ℝ) :
    (t.mapVars ι).eval w ↔ t.eval (w ∘ ι) := by
  induction t <;> simp_all [mapVars,eval,Term.eval_mapVars]

theorem Formula.mapVars_preserve (t : Formula A) (n : ℕ) :
    (t.mapVars ι).size = t.size ∧ ((t.mapVars ι).quadratic n ↔ t.quadratic n) := by
  induction t with
  | eq x y | le x y | lt x y =>
    simp [mapVars,size,quadratic,(x.mapVars_preserve ι n).1,(x.mapVars_preserve ι n).2.1,
      (x.mapVars_preserve ι n).2.2,(y.mapVars_preserve ι n).1,(y.mapVars_preserve ι n).2.1,
      (y.mapVars_preserve ι n).2.2]
  | _ => simp_all [mapVars,size,quadratic]

namespace Hinge

open Flare Rim

variable {F V : Type}
abbrev Labels (F V : Type) := Names F V ⊕ V × F × F
abbrev Clause (F V : Type) := Formula (Labels F V)
abbrev Table (F V : Type) := V → F → F → F → F → Bool

def Faithful (uses : F → V → Prop) (adj : V → V → Prop) (tab : Table F V) : Prop :=
  ∀ i f h a b, uses f i → uses h i → uses a i → uses b i →
    f ≠ a → f ≠ b → h ≠ a → h ≠ b →
    (tab i f h a b = true ↔ Bypass (linkEdges uses adj i) (.inl f) (.inl h) (.inl a) (.inl b))

def mark (i : V) (f h : F) : Term (Labels F V) := .var (.inr (i,f,h))

def tie (f h : F) (i : V) : Clause F V :=
  .and (.eq ((xy f i).1.mapVars Sum.inl) ((xy h i).1.mapVars Sum.inl))
    (.and (.eq ((xy f i).2.mapVars Sum.inl) ((xy h i).2.mapVars Sum.inl))
      (.or (.lt (.int 0) (mark i f h)) (.lt (.int 0) (mark i h f))))

def branch (vertices : List V) (h f : F) : Clause F V :=
  .and (.lt ((rnk h).mapVars Sum.inl) ((rnk f).mapVars Sum.inl))
    (someOf vertices (tie h f))

def block [DecidableEq F] (tab : Table F V) (i : V) (f h a b : F) : Clause F V :=
  .or (.const (decide (f = a ∨ f = b ∨ h = a ∨ h = b ∨ tab i f h a b = true)))
    (.or (.le (mark i f h) (.int 0)) (.le (mark i a b) (.int 0)))

variable [DecidableEq F] [DecidableEq V]

def rooted (fs : List F) (vs : F → List V) (root : F) : Clause F V :=
  allOf fs fun f => .or (.const (decide (f = root))) (someOf fs fun h =>
    branch ((vs f).filter (fun i => decide (i ∈ vs h))) h f)

def checks (fs : List F) (vs : F → List V) (tab : Table F V) : Clause F V :=
  allOf fs fun f => allOf (vs f) fun i => allOf fs fun h =>
    allOf fs fun a => allOf fs fun b => block tab i f h a b

def build (fs : List F) (vs : F → List V) (pos : V → Point) (root : F)
    (tab : Table F V) : Clause F V :=
  .and ((compile fs vs pos root).mapVars Sum.inl)
    (.and (rooted fs vs root) (checks fs vs tab))

noncomputable section
variable (vs : F → List V) (w : Labels F V → ℝ)
def active (i : V) (f h : F) :=
  0 < w (.inr (i,f,h)) ∧ uses vs f i ∧ uses vs h i ∧
    g (w ∘ Sum.inl) f i = g (w ∘ Sum.inl) h i

def step (j : V → F → F → Prop) (f h : F) := ∃ i, j i f h ∨ j i h f

omit [DecidableEq F] in
theorem branch_iff (f h : F) :
    (branch ((vs f).filter (fun i => decide (i ∈ vs h))) h f).eval w ↔
      (rnk h).eval (w ∘ Sum.inl) < (rnk f).eval (w ∘ Sum.inl) ∧ step (active vs w) h f := by
  simp only [branch,Formula.eval,eval_some,tie,Term.eval_mapVars,mark,Term.eval,Int.cast_zero,
    step,active,uses,List.mem_filter,decide_eq_true_eq,g,value,Prod.mk.injEq]
  constructor
  · rintro ⟨lt,i,⟨x,y⟩,r,s,t|t⟩
    · exact ⟨lt,i,.inl ⟨t,y,x,r,s⟩⟩
    · exact ⟨lt,i,.inr ⟨t,x,y,r.symm,s.symm⟩⟩
  · rintro ⟨lt,i,⟨t,y,x,r,s⟩|⟨t,x,y,r,s⟩⟩
    · exact ⟨lt,i,⟨x,y⟩,r,s,.inl t⟩
    · exact ⟨lt,i,⟨x,y⟩,r.symm,s.symm,.inr t⟩

variable (fs : List F) (full : ∀ f, f ∈ fs)
include full

theorem rooted_iff (root : F) : (rooted fs vs root).eval w ↔
    Parents (step (active vs w)) root (fun f => (rnk f).eval (w ∘ Sum.inl)) := by
  simp only [rooted,eval_all,Formula.eval,eval_some,branch_iff,full,decide_eq_true_eq,
    Parents,true_implies,true_and]

omit [DecidableEq V] in
theorem checks_iff (tab : Table F V) : (checks fs vs tab).eval w ↔
    ∀ i f h a b, uses vs f i → 0 < w (.inr (i,f,h)) → 0 < w (.inr (i,a,b)) →
      f ≠ a → f ≠ b → h ≠ a → h ≠ b → tab i f h a b = true := by
  simp only [checks,eval_all,full,true_implies,block,Formula.eval,decide_eq_true_eq,mark,
    Term.eval,Int.cast_zero,uses]
  constructor
  · intro H i f h a b hit x y fa fb ha hb
    rcases H f i hit h a b with (n|n|n|n|good)|l|l
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact good
    · exact (x.not_ge l).elim
    · exact (y.not_ge l).elim
  · intro H f i hit h a b
    by_cases x : 0 < w (.inr (i,f,h))
    · by_cases y : 0 < w (.inr (i,a,b))
      · left
        by_cases fa : f = a
        · exact .inl fa
        by_cases fb : f = b
        · exact .inr (.inl fb)
        by_cases ha : h = a
        · exact .inr (.inr (.inl ha))
        by_cases hb : h = b
        · exact .inr (.inr (.inr (.inl hb)))
        exact .inr (.inr (.inr (.inr (H i f h a b hit x y fa fb ha hb))))
      · exact .inr (.inr (le_of_not_gt y))
    · exact .inr (.inl (le_of_not_gt x))

end
end Hinge
end VertexDecision.ETR

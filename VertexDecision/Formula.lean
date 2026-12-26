import VertexDecision.Membership

namespace VertexDecision.ETR
open Flare

inductive Term (A : Type)
  | var (a : A)
  | int (i : ℤ)
  | sub (a b : Term A)
  | add (a b : Term A)
  | mul (a b : Term A)

inductive Formula (A : Type)
  | const (b : Bool)
  | eq (a b : Term A)
  | le (a b : Term A)
  | lt (a b : Term A)
  | and (a b : Formula A)
  | or (a b : Formula A)

variable {A B : Type}

noncomputable def Term.eval (w : A → ℝ) : Term A → ℝ
  | .var a => w a
  | .int i => i
  | .add a b => a.eval w + b.eval w
  | .sub a b => a.eval w - b.eval w
  | .mul a b => a.eval w * b.eval w

def Formula.eval (w : A → ℝ) : Formula A → Prop
  | .const b => b = true
  | .eq a b => a.eval w = b.eval w
  | .le a b => a.eval w ≤ b.eval w
  | .lt a b => a.eval w < b.eval w
  | .and a b => a.eval w ∧ b.eval w
  | .or a b => a.eval w ∨ b.eval w

def allOf (xs : List B) (f : B → Formula A) : Formula A :=
  xs.foldr (fun b g => .and (f b) g) (.const true)

def someOf (xs : List B) (f : B → Formula A) : Formula A :=
  xs.foldr (fun b g => .or (f b) g) (.const false)

theorem eval_all (w : A → ℝ) (xs : List B) (f : B → Formula A) :
    (allOf xs f).eval w ↔ ∀ b ∈ xs, (f b).eval w := by
  unfold allOf
  induction xs with
  | nil => simp [Formula.eval]
  | cons b xs ih => simp only [List.foldr_cons, Formula.eval, ih, List.forall_mem_cons]

theorem eval_some (w : A → ℝ) (xs : List B) (f : B → Formula A) :
    (someOf xs f).eval w ↔ ∃ b ∈ xs, (f b).eval w := by
  unfold someOf
  induction xs with
  | nil => simp [Formula.eval]
  | cons b xs ih => simp [Formula.eval,ih]

abbrev Names (F V : Type) := (F × V × Bool) ⊕ F ⊕ (F × F × Fin 3)
abbrev Point := ℤ × ℤ × ℤ

noncomputable def spatial (p : Point) : V3 := (p.1,p.2.1,p.2.2)
def distSq (p q : Point) : ℤ :=
  (p.1-q.1)^2 + (p.2.1-q.2.1)^2 + (p.2.2-q.2.2)^2

variable {F V : Type}
abbrev Expr (F V : Type) := Term (Names F V)
abbrev Test (F V : Type) := Formula (Names F V)
abbrev Vec (F V : Type) := Expr F V × Expr F V

def xy (f : F) (i : V) : Vec F V := (.var (.inl (f,i,false)), .var (.inl (f,i,true)))
def rnk (f : F) : Expr F V := .var (.inr (.inl f))
def nrm (f h : F) : Vec F V :=
  (.var (.inr (.inr (f,h,0))), .var (.inr (.inr (f,h,1))))
def offset (f h : F) : Expr F V := .var (.inr (.inr (f,h,2)))
def dot (u v : Vec F V) : Expr F V := .add (.mul u.1 v.1) (.mul u.2 v.2)
def diff (u v : Vec F V) : Vec F V := (.sub u.1 v.1,.sub u.2 v.2)

def rigid (pos : V → Point) (f : F) (i j : V) : Test F V :=
  let d := diff (xy f i) (xy f j)
  .eq (dot d d) (.int (distSq (pos i) (pos j)))

def lines (a b : List V) (f h : F) : Test F V :=
  let n := nrm f h
  let u := offset f h
  .and (.lt (.int 0) (dot n n))
    (.or (allOf a (fun i => .eq (dot n (xy f i)) u))
      (.or (allOf b (fun i => .eq (dot n (xy h i)) u))
        (.and (allOf a (fun i => .le (dot n (xy f i)) u))
          (allOf b (fun i => .le u (dot n (xy h i)))))))

def parent (is : List V) (h f : F) : Test F V :=
  .and (.lt (rnk h) (rnk f)) (someOf is fun i =>
    .and (.eq (xy f i).1 (xy h i).1) (.eq (xy f i).2 (xy h i).2))

def compile [DecidableEq F] [DecidableEq V] (fs : List F) (vs : F → List V)
    (pos : V → Point) (root : F) : Test F V :=
  allOf fs fun f =>
    .and (allOf (vs f) fun i => allOf (vs f) fun j => rigid pos f i j)
      (.and (allOf fs fun h => if f = h then .const true else lines (vs f) (vs h) f h)
        (.or (.const (decide (f = root))) (someOf fs fun h =>
          parent ((vs f).filter (fun i => decide (i ∈ vs h))) h f)))

noncomputable section

def value (w : Names F V → ℝ) (p : Vec F V) : V2 := (p.1.eval w,p.2.eval w)
def g (w : Names F V → ℝ) (f : F) (i : V) := value w (xy f i)

theorem positive (u : V2) : 0 < dot2 u u ↔ u ≠ 0 := by
  constructor
  · rintro h rfl; simp [dot2] at h
  · intro h
    by_contra! e
    unfold dot2 at e
    apply h
    apply Prod.ext <;> simp <;> nlinarith [sq_nonneg u.1,sq_nonneg u.2]

def Pass (n : V2) (t : ℝ) (A B : Set V2) :=
  n ≠ 0 ∧ ((∀ p ∈ A, dot2 n p = t) ∨ (∀ p ∈ B, dot2 n p = t) ∨
      (∀ p ∈ A, dot2 n p ≤ t) ∧ (∀ p ∈ B, t ≤ dot2 n p))

theorem pass_iff (A B : Set V2) : (∃ n t, Pass n t A B) ↔ Apart A B := by
  constructor
  · rintro ⟨n,t,z,a|b|⟨a,b⟩⟩
    · exact .inl ⟨n,t,z,a⟩
    · exact .inr (.inl ⟨n,t,z,b⟩)
    · exact .inr (.inr ⟨n,t,z,a,b⟩)
  · rintro (⟨n,t,z,a⟩|⟨n,t,z,b⟩|⟨n,t,z,a,b⟩)
    · exact ⟨n,t,z,.inl a⟩
    · exact ⟨n,t,z,.inr (.inl b)⟩
    · exact ⟨n,t,z,.inr (.inr ⟨a,b⟩)⟩

variable (vs : F → List V) (w : Names F V → ℝ)

def uses (f : F) (i : V) := i ∈ vs f

theorem eval_dot (a b : Vec F V) :
    (dot a b).eval w = dot2 (value w a) (value w b) := rfl

theorem eval_lines (f h : F) :
    (lines (vs f) (vs h) f h).eval w ↔
    Pass (value w (nrm f h)) ((offset f h).eval w)
      (corners (uses vs) (g w) f) (corners (uses vs) (g w) h) := by
  simp only [lines, Formula.eval, eval_all, eval_dot, Term.eval, Int.cast_zero,
    positive, Pass, corners, Set.forall_mem_image, Set.mem_ofPred_eq, uses,g]

theorem eval_rigid (pos : V → Point) (f : F) (i j : V) :
    (rigid pos f i j).eval w ↔
      sq2 (g w f i-g w f j) = sq3 (spatial (pos i)-spatial (pos j)) := by
  simp [rigid, Formula.eval, Term.eval, dot, diff, sq2, dot2, sq3, dot3,
    g,value,distSq,spatial,pow_two]

variable [DecidableEq F] [DecidableEq V] (fs : List F) (full : ∀ f, f ∈ fs)

include full in
theorem compile_spec (pos : V → Point) (root : F) :
    (compile fs vs pos root).eval w ↔
    (∀ f i j, uses vs f i → uses vs f j →
      sq2 (g w f i-g w f j) = sq3 (spatial (pos i)-spatial (pos j))) ∧
    (∀ f h, f ≠ h → Pass (value w (nrm f h)) ((offset f h).eval w)
      (corners (uses vs) (g w) f) (corners (uses vs) (g w) h)) ∧
    Parents (contact (uses vs) (g w)) root (fun f => (rnk f).eval w) := by
  have l (f h : F) :
      ((if f = h then Formula.const true else lines (vs f) (vs h) f h).eval w) ↔
      (f ≠ h → Pass (value w (nrm f h)) ((offset f h).eval w)
        (corners (uses vs) (g w) f) (corners (uses vs) (g w) h)) := by
    by_cases e : f=h
    · simp [e,Formula.eval]
    · rw [ite_eq_right e,eval_lines]; simp [e]
  have p (f h : F) :
      (parent ((vs f).filter (fun i => decide (i ∈ vs h))) h f).eval w ↔
      (rnk h).eval w < (rnk f).eval w ∧ contact (uses vs) (g w) h f := by
    simp only [parent,Formula.eval,eval_some,List.mem_filter,decide_eq_true_eq,
      contact,uses,g,value,Prod.mk.injEq]
    constructor
    · rintro ⟨z,i,⟨a,b⟩,u,v⟩; exact ⟨z,i,b,a,u.symm,v.symm⟩
    · rintro ⟨z,i,b,a,u,v⟩; exact ⟨z,i,⟨a,b⟩,u.symm,v.symm⟩
  simp only [compile,eval_all,eval_some,Formula.eval,p,l,eval_rigid,full,true_implies,
    true_and,decide_eq_true_eq,Parents,uses]
  constructor
  · intro H
    exact ⟨fun f i j a b => (H f).1 i a j b, fun f => (H f).2.1, fun f => (H f).2.2⟩
  · rintro ⟨a,b,c⟩ f
    exact ⟨fun i u j v => a f i j u v, b f,c f⟩

include full in
theorem correct [Fintype F] (pos : V → Point) (root : F)
    {face : F → V3 → Prop} (eq : face = FaceOn (spatial ∘ pos) (uses vs))
    (inj : Function.Injective (spatial ∘ pos)) :
    (∃ w, (compile fs vs pos root).eval w) ↔ (∃ D : Development face, D.connected) := by
  rw [development_iff eq inj root]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨a,b,c⟩ := (compile_spec vs y fs full pos root).mp h
    refine ⟨g y,fun f => (rnk f).eval y,a,?_,c⟩
    exact fun f k ne => (pass_iff _ _).mp ⟨_,_,b f k ne⟩
  · rintro ⟨z,r,a,b,c⟩
    have pick (f h : F) : ∃ n t, f ≠ h → Pass n t (corners (uses vs) z f)
        (corners (uses vs) z h) := by
      by_cases e : f = h
      · exact ⟨0,0,fun k => (k e).elim⟩
      obtain ⟨n,t,p⟩ := (pass_iff _ _).mpr (b f h e)
      exact ⟨n,t,fun _ => p⟩
    choose n t proof using pick
    let y : Names F V → ℝ
      | .inl (f,i,false) => (z f i).1
      | .inl (f,i,true) => (z f i).2
      | .inr (.inl f) => r f
      | .inr (.inr (f,h,j)) =>
        if j = 0 then (n f h).1 else if j = 1 then (n f h).2 else t f h
    exact ⟨y,(compile_spec vs y fs full pos root).mpr ⟨a,proof,c⟩⟩

end
end VertexDecision.ETR

import VertexDecision.DiskNormalize
import VertexDecision.RimLimit

namespace VertexDecision.DiskSection.Alg
open Flare DiskArms

structure Q where
  val : ℚ
  cost : ℕ
  prev : ℕ

namespace Q

def read (q : ℚ) : Q := ⟨q,1,0⟩
def peak (q : Q) := max q.prev (max q.val.num.natAbs q.val.den)

instance : Add Q := ⟨fun x y => ⟨x.val+y.val,x.cost+y.cost+1,max x.peak y.peak⟩⟩
instance : Sub Q := ⟨fun x y => ⟨x.val-y.val,x.cost+y.cost+1,max x.peak y.peak⟩⟩
instance : Mul Q := ⟨fun x y => ⟨x.val*y.val,x.cost+y.cost+1,max x.peak y.peak⟩⟩
instance : Div Q := ⟨fun x y => ⟨x.val/y.val,x.cost+y.cost+1,max x.peak y.peak⟩⟩

noncomputable def real (q : Q) : ℝ := q.val

@[simp] theorem reading (r : ℚ) : (read r).real = r := rfl
@[simp] theorem add (x y : Q) : (x+y).real = x.real+y.real := Rat.cast_add _ _
@[simp] theorem sub (x y : Q) : (x-y).real = x.real-y.real := Rat.cast_sub _ _
@[simp] theorem mul (x y : Q) : (x*y).real = x.real*y.real := Rat.cast_mul _ _
@[simp] theorem div (x y : Q) : (x/y).real = x.real/y.real := Rat.cast_div _ _

def nz (x : Q) : Bool := decide (x.val ≠ 0)

@[simp] theorem nz_iff (x : Q) : x.nz = true ↔ x.real ≠ 0 := by simp [nz,real]

end Q

abbrev P := ℚ × ℚ × ℚ
abbrev T := Q × Q × Q
def read (x : P) : T := (Q.read x.1,Q.read x.2.1,Q.read x.2.2)
def output (x : T) : P := (x.1.val,x.2.1.val,x.2.2.val)
noncomputable def embed (x : P) : V3 := (x.1,x.2.1,x.2.2)
noncomputable def real (x : T) : V3 := (x.1.real,x.2.1.real,x.2.2.real)
def expense (x : T) : ℕ := x.1.cost+x.2.1.cost+x.2.2.cost
@[simp] theorem embed_out (x : T) : embed (output x) = real x := rfl
@[simp] theorem real_read (x : P) : real (read x) = embed x := rfl

def orient (a b c : T) : Q :=
  (b.1-a.1)*(c.2.1-a.2.1)-(b.2.1-a.2.1)*(c.1-a.1)
def rise (a b c : T) : Q :=
  (b.1-a.1)*(c.2.2-a.2.2)-(b.2.2-a.2.2)*(c.1-a.1)
def grad (p : Fin 3 → P) : Q × Q :=
  let a := read (p 0)
  let b := read (p 1)
  let c := read (p 2)
  let d := orient a b c
  (((b.2.2-a.2.2)*(c.2.1-a.2.1)-(b.2.1-a.2.1)*(c.2.2-a.2.2))/d,rise a b c/d)

theorem grad_eq {M q : ℝ} {g : V2} {p : Fin 3 → P} (h : Ready M q (embed ∘ p) g) :
    (grad p).1.real = g.1 ∧ (grad p).2.real = g.2 := by
  have a := h.rise 0 1
  have b := h.rise 0 2
  have d := h.area
  simp only [grad,orient,rise,read,Q.div,Q.sub,Q.mul,Q.reading]
  simp only [Function.comp_apply,embed,Separation.orient] at a b d
  constructor <;> apply (div_eq_iff d).mpr
  · linear_combination (((p 2).2.1:ℝ)-(p 0).2.1)*a - (((p 1).2.1:ℝ)-(p 0).2.1)*b
  · linear_combination (((p 1).1:ℝ)-(p 0).1)*b - (((p 2).1:ℝ)-(p 0).1)*a

def choose {I : Type} (z : I) (ls : List I) (p : I → Bool) : I :=
  (ls.find? p).getD z

theorem chosen {I : Type} (z : I) (ls : List I) (p : I → Bool)
    (good : ∃ i ∈ ls, p i = true) : p (choose z ls p) = true := by
  induction ls with
  | nil => simp at good
  | cons x xs ih =>
    by_cases e : p x = true
    · simp [choose,List.find?,e]
    obtain ⟨i,h,a⟩ := good
    have t : i ∈ xs := (List.mem_cons.mp h).resolve_left (by rintro rfl; exact e a)
    simpa [choose,List.find?,e] using ih ⟨i,t,a⟩

def first {n : ℕ} (ok : Fin (n+1) → Bool) := choose 0 (List.finRange (n+1)) ok

theorem hit {n : ℕ} (ok : Fin (n+1) → Bool) (h : ∃ j, ok j = true) :
    ok (first ok) = true := by
  obtain ⟨j,e⟩ := h
  exact chosen _ _ _ ⟨j,by simp,e⟩

def perm : Fin 6 → Order
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 2
  | 4 => (Equiv.swap 1 2).trans (Equiv.swap 0 2)
  | _ => (Equiv.swap 0 1).trans (Equiv.swap 0 2)

theorem perm_onto (σ : Order) : ∃ i, perm i = σ := by
  have covers : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ j : Fin 6, perm j 0 = a ∧ perm j 1 = b ∧ perm j 2 = c := by decide
  obtain ⟨i,x,y,z⟩ := covers (σ 0) (σ 1) (σ 2)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  refine ⟨i,Equiv.ext ?_⟩
  intro k
  fin_cases k <;> assumption

def sign (p : Fin 3 → P) (σ : Order) : ℚ :=
  if (p (σ 1)).1 < (p (σ 2)).1 then 1 else -1
def eligible (p : Fin 3 → P) (j : Fin 6) : Bool :=
  let σ := perm j
  let s := sign p σ
  decide (0 < s*((p (σ 2)).1-(p (σ 1)).1) ∧
    s*((p (σ 2)).1-(p (σ 1)).1) ≤ s*((p (σ 1)).1-(p (σ 0)).1))
def sorted (p : Fin 3 → P) := perm (first (eligible p))

theorem eligible_iff (p : Fin 3 → P) (j : Fin 6) :
    let σ := perm j
    let s := (sign p σ:ℝ)
    let u := embed ∘ p
    eligible p j = true ↔ 0 < s*((u (σ 2)).1-(u (σ 1)).1) ∧
      s*((u (σ 2)).1-(u (σ 1)).1) ≤ s*((u (σ 1)).1-(u (σ 0)).1) := by
  simp [eligible,embed,← Rat.cast_sub,← Rat.cast_mul]

theorem sorted_good {M q : ℝ} {g : V2} {p : Fin 3 → P} (h : Ready M q (embed ∘ p) g) :
    eligible p (first (eligible p)) = true := by
  apply hit
  obtain ⟨σ,s,sg,a,b⟩ := rim_ordered h.distinct
  obtain ⟨j,rfl⟩ := perm_onto σ
  refine ⟨j,(eligible_iff p j).mpr ?_⟩
  have e : (sign p (perm j) : ℝ) = s := by
    simp only [Function.comp_apply,embed] at a
    unfold sign
    split <;> rename_i t
    · have l : ((p (perm j 1)).1:ℝ) < (p (perm j 2)).1 := by exact_mod_cast t
      rcases sg with rfl|rfl
      · simp
      · linarith only [a,l]
    · have l : ((p (perm j 2)).1:ℝ) ≤ (p (perm j 1)).1 := by exact_mod_cast le_of_not_gt t
      rcases sg with rfl|rfl
      · linarith only [a,l]
      · simp
  rw [e]
  exact ⟨a,b⟩

end VertexDecision.DiskSection.Alg

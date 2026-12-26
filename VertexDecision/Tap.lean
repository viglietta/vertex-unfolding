import VertexDecision.Rods
import VertexDecision.Descriptor

namespace VertexDecision.Trace.Build
open VertexDecision.Array
open scoped Classical

inductive Test
  | zero | slant | low | high | lower | upper
  deriving DecidableEq, Repr

noncomputable def Test.rise (k : ℝ) : Test → ℝ
  | .zero | .slant => 0
  | .low => k/2
  | .high => -(2*k)
  | .lower => k
  | .upper => -k

noncomputable def Test.skew : Test → ℝ
  | .slant => 1
  | _ => 0

inductive Device
  | check (t : Test)
  | hinge
  | bar (long : Bool)
  deriving DecidableEq, Repr

def Device.kind : Device → RodKind
  | .check _ => .compare
  | .hinge => .hinge
  | .bar _ => .bar

def pair (t : Test) (i : Fin 8) := if i.val ≤ 1 then some (Device.check t) else none

def testPin (i : Fin 8) : Option Device :=
  if i.val < 3 then some (.check .zero) else if i = 3 then some .hinge else none

variable {n m : ℕ}

def code (Q : Fin m → Equation (Fin n)) : Slot → Fin 8 → Option Device
  | z@(.across i j), a =>
    if a.val < 4 then testPin a
    else if i < n ∧ j = 0 then
      if a = 4 then some (.check .low)
      else if a = 5 then some (.check .high)
      else if VertexDecision.Array.Task.choose Q z = some (.unit i) then
        if a = 6 then some (.check .lower) else some (.check .upper)
      else none
    else none
  | .rise _ _, a => testPin a
  | .link _ _, a => pair .zero a
  | .lower _ _, a => pair .slant a
  | z@(.diagonal i j), a =>
    if i < n ∧ i = j then pair .slant a
    else match VertexDecision.Array.Task.choose Q z with
      | some (.bar _ _ long) => if a = 0 then some (.bar long) else none
      | some (.diagonal _ _) => pair .slant a
      | _ => none
  | z@(.upper i j), a =>
    if VertexDecision.Array.Task.choose Q z = some (.sum i j) then pair .slant a else none

def active (Q : Fin m → Equation (Fin n)) (p : Port) := (code Q p.slot p.num).isSome = true

structure Tap (Q : Fin m → Equation (Fin n)) where
  port : Port
  dev : Device
  use : port.Used (n+3*m)
  assigned : code Q port.slot port.num = some dev

namespace Tap
variable {Q : Fin m → Equation (Fin n)}

def kind (p : Tap Q) := p.dev.kind
def left (p : Tap Q) := p.port.left

theorem live (p : Tap Q) : active Q p.port := by simp [active,p.assigned]

theorem unique : Function.Injective (port (Q := Q)) := by
  rintro ⟨p,x,u,e⟩ ⟨q,y,v,d⟩ h
  change p=q at h
  subst q
  obtain rfl := Option.some.inj (e.symm.trans d)
  rfl

def peer (p : Tap Q) : Tap Q := ⟨p.port.peer,p.dev,p.use,p.assigned⟩

@[simp] theorem peer_twice (p : Tap Q) : p.peer.peer = p :=
  unique (Port.peer_twice _)

def tie (Q : Fin m → Equation (Fin n)) (e : Spine.Hinge (n+3*m)) (l : Bool) : Tap Q :=
  ⟨⟨pin e,3,l⟩,.hinge,(pin_used e).1,by rcases e with (j|ij)|ij <;> rfl⟩

theorem tie_inj {e f : Spine.Hinge (n+3*m)} {l u : Bool}
    (eq : tie Q e l = tie Q f u) : e=f ∧ l=u :=
  ⟨pin_unique (congrArg (fun t => t.port.slot) eq),congrArg left eq⟩

theorem source (p : Tap Q) (h : p.kind = .hinge) :
    ∃ e, p = tie Q e p.left := by
  obtain ⟨⟨z,a,l⟩,d,u,c⟩ := p
  change z.used (n+3*m) at u
  change code Q z a = some d at c
  change d.kind = .hinge at h
  have dd : d = .hinge := by cases d <;> first | rfl | contradiction
  subst d
  cases z with
  | across i j =>
    have eq : a=3 := by simp only [code,testPin] at c; split_ifs at c <;> first | assumption | contradiction
    subst a
    exact ⟨.inl (.inr (⟨i,u.1⟩,⟨j,Nat.lt_succ_of_le u.2⟩)),rfl⟩
  | rise i j =>
    have eq : a=3 := by simp only [code,testPin] at c; split_ifs at c <;> first | assumption | contradiction
    subst a
    cases i with
    | zero => exact ⟨.inl (.inl ⟨j,u.2⟩),rfl⟩
    | succ i => exact ⟨.inr (⟨i,u.1⟩,⟨j,u.2⟩),rfl⟩
  | diagonal i j =>
    simp only [code,pair] at c
    repeat' first | contradiction | split at c | simp at c
  | _ => simp only [code,pair] at c; split_ifs at c; contradiction

def serial : Slot → Fin 6 × ℕ × ℕ
  | .across i j => (0,i,j)
  | .rise i j => (1,i,j)
  | .link i j => (2,i,j)
  | .diagonal i j => (3,i,j)
  | .lower i j => (4,i,j)
  | .upper i j => (5,i,j)

theorem serial_inj : Function.Injective serial := by
  intro a b h
  cases a <;> cases b <;> simp [serial] at h ⊢ <;> exact h

abbrev Address (L : ℕ) := Fin 6 × Fin (L+1) × Fin (L+1) × Fin 8 × Bool

def addr (p : Tap Q) : Address (n+3*m) :=
  let z := p.port.slot
  have b : (serial z).2.1 ≤ n+3*m ∧ (serial z).2.2 ≤ n+3*m := by
    have u : z.used (n+3*m) := p.use
    revert u
    cases z <;> simp [Slot.used,serial] <;> omega
  ((serial z).1,⟨_,Nat.lt_succ_of_le b.1⟩,⟨_,Nat.lt_succ_of_le b.2⟩,p.port.num,p.left)

theorem addr_inj : Function.Injective (addr (Q := Q)) := by
  intro a b h
  apply unique
  simp only [addr,Prod.mk.injEq,Fin.mk.injEq,left] at h
  obtain ⟨i,j,k,l,r⟩ := h
  have t := serial_inj (a₁ := a.port.slot) (a₂ := b.port.slot)
    (Prod.ext i (Prod.ext j k))
  cases a; cases b
  rename_i u _ _ _ v _ _ _
  cases u; cases v
  simp only at t l r ⊢
  rw [t,l,r]

noncomputable instance finite (Q : Fin m → Equation (Fin n)) : Fintype (Tap Q) :=
  Fintype.ofInjective addr addr_inj

theorem count (Q : Fin m → Equation (Fin n)) :
    Fintype.card (Tap Q) ≤ 6*((n+3*m+1)*((n+3*m+1)*(8*2))) := by
  apply (Fintype.card_le_of_injective _ (addr_inj (Q := Q))).trans
  simp [Address]

end Tap
end VertexDecision.Trace.Build

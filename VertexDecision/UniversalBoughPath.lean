import VertexDecision.UniversalClearFramePins

noncomputable section
namespace VertexDecision.Universal.Bough
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Site)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v w : Distance.Block Q} {e : Rail u h Q} {p q : Pt}

def Thin (U : Pt → Prop) : Prop := ∃ a b, ∀ q, U q → q = a ∨ q = b

def Third (s : Site Q) :=
  s.1.kind = .hinge ∧ s.2.val = if s.1.left then 39 else 43

def ahead (r : RodKind) (b : Bool) (i : ℕ) :=
  if i = (Wire.last r false).val then Wire.goal r false
  else if i = (Wire.last r true).val then Wire.goal r true
  else Wire.way r b (i+1)

def forward (s : Site Q) := Wire.atPort s.1.port (ahead s.1.kind s.1.left s.2.val)
def forked (s : Site Q) := Wire.atPort s.1.port (Wire.way s.1.kind s.1.left 48)

theorem ahead_last (r : RodKind) (b k : Bool) :
    ahead r b (Wire.last r k).val = Wire.goal r k := by
  cases r <;> cases k <;> rfl

theorem latter {r : RodKind} {b : Bool} {i : ℕ} (lo : i ≠ 0)
    (hi : i < Wire.extent r) (ord : ¬ (r = .hinge ∧ i = 48)) :
    ahead r b (Wire.prior r b i) = Wire.way r b i := by
  have off (k : Bool) : i-1 ≠ (Wire.last r k).val := by
    cases r <;> cases k <;> simp [Wire.last,Wire.extent] at ord hi ⊢ <;> omega
  rw [ahead,Wire.prior,ite_eq_right ord,ite_eq_right (off false),ite_eq_right (off true),
    Nat.sub_add_cancel (by omega)]

theorem outs {s : Site Q} (k : Wire.uses u h s q) :
    q = Wire.fromAt s ∨ q = forward s ∨ Third s ∧ q = forked s := by
  rcases k with g|⟨t,o,rfl,rfl⟩|⟨l,rfl,rfl⟩
  · exact .inl g
  · by_cases a : t.1.kind = .hinge ∧ t.2.val = 48
    · refine .inr (.inr ⟨⟨a.1,?_⟩,?_⟩)
      · exact ite_eq_left a
      change Wire.atPort _ (Wire.way _ _ t.2.val) = _
      rw [a.2]
      rfl
    exact .inr (.inl (congrArg (Wire.atPort t.1.port) (latter (b:=t.1.left) o t.2.isLt a).symm))
  exact .inr (.inl (congrArg (Wire.atPort (Wire.onTap l).port)
    (ahead_last (Wire.onTap l).kind (Wire.onTap l).left (Wire.key l)).symm))

theorem narrow_wire {s : Site Q} (k : ¬ Third s) : Thin (Wire.uses u h s) := by
  refine ⟨Wire.fromAt s,forward s,fun q g => ?_⟩
  rcases outs g with a|a|a
  · exact .inl a
  · exact .inr a
  exact (k a.1).elim

theorem no_third_up {s : Site Q} (k : Third s) (o : s.2.val ≠ 0) : ¬ Third (Wire.up s o) := by
  have g : ¬ (s.1.kind = .hinge ∧ s.2.val = 48) := by
    have z := k.2
    split at z <;> omega
  intro a
  have b := a.2
  change Wire.prior s.1.kind s.1.left s.2.val = _ at b
  rw [Wire.prior,ite_eq_right g] at b
  change s.2.val-1 = (if s.1.left then 39 else 43) at b
  have z := k.2
  omega

theorem end_thin (l : Lattice.LeadsOf u h Q) : ¬ Third (Wire.mouth l) := by
  rintro ⟨a,b⟩
  change (Wire.onTap l).kind = .hinge at a
  change (Wire.last _ _).val = _ at b
  rw [a] at b
  simp only [Wire.last] at b
  split_ifs at b <;> simp at b

end VertexDecision.Universal.Bough


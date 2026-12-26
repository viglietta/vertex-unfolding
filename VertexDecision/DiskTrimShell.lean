import VertexDecision.DiskAllocation
import VertexDecision.DiskTrimMap
import VertexDecision.DiskSizes
import VertexDecision.DiskSocket

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)

abbrev TrimV (V P B : Type) (sel : Nonroot r → Fin 3) :=
  CoreV V P B sel ⊕ UnitDisk P sel × Option Trim.Index

abbrev TrimF (U P : Type) (sel : Nonroot r → Fin 3) :=
  CoreF U P sel ⊕ UnitDisk P sel × Trim.Panel

def trimPoint (d : UnitDisk P sel) : Trim.Pt → TrimV V P B sel
  | .inl i => .inl (socket sel d (chart d i))
  | .inr i => .inr (d,i)

def trimUses : TrimF U P sel → TrimV V P B sel → Prop
  | .inl f, .inl x => L.coreUses special sel order C count f x
  | .inl _, .inr _ => False
  | .inr (d,f), v => ∃ i, Trim.has (g d) f i ∧ trimPoint sel chart d i = v

omit [Fintype P] [Fintype T] in
theorem trimPoint_inj {d e : UnitDisk P sel} {i j : Trim.Pt}
    (eq : trimPoint (V:=V) (B:=B) sel chart d i = trimPoint sel chart e j) :
    d = e ∧ i = j := by
  rcases i with a|a <;> rcases j with b|b <;> simp [trimPoint,socket] at eq
  · obtain ⟨h,rfl⟩ := eq
    exact ⟨rfl,congrArg Sum.inl ((chart d).injective h)⟩
  exact ⟨eq.1,congrArg Sum.inr eq.2⟩

local notation "use26" => L.trimUses special sel order chart C count g

theorem trim_count (d : UnitDisk P sel) (i : Trim.Pt) {k : ℕ}
    (a : Few (fun f => Trim.has (g d) f i) k) :
    Few (fun z : UnitDisk P sel × Trim.Panel =>
      use26 (.inr z) (trimPoint sel chart d i)) k := by
  apply a.map (fun f => (d,f))
  rintro ⟨e,f⟩ ⟨j,h,eq⟩
  obtain ⟨rfl,rfl⟩ := trimPoint_inj sel chart eq
  exact ⟨f,h,rfl⟩

theorem trim_size [Fintype V] [Fintype B] (n : ℕ)
    (plates : ∀ u, Flags.mass (C.plate u) ≤ n) (f : TrimF U P sel) :
    Flags.mass (use26 f) ≤ max n 8 := by
  apply Few.mass.mp
  rcases f with f|⟨d,f⟩
  · have s := Few.mass.mpr (L.side_bound special sel order chart C count n plates (.inl f))
    have small := s.inject (original (V:=V) (B:=B) sel)
      (r:=L.coreUses special sel order C count f)
      (fun i w => (L.shell_old special sel order chart C count f i).mpr w)
      (fun _ _ _ _ e => original_inj sel e)
    apply small.map Sum.inl
    rintro (v|v) h
    · exact ⟨v,h,rfl⟩
    contradiction
  apply Few.weaken (n:=4) _ ((by decide : 4 ≤ 8).trans (le_max_right _ _))
  exact (Trim.arity (g d) f).map (trimPoint sel chart d) (fun _ h => h)

def Priority (g : UnitDisk P sel → Fin 3) :=
  ∀ d, L.demand special sel order (chart d 1,d) ≤ 7 → g d = 1

theorem trim_priority (pr : L.Priority special sel order chart g)
    (d : UnitDisk P sel) (i : Fin 3)
    (le : L.demand special sel order (i,d) ≤ 7) :
    Trim.capacity (g d) ((chart d).symm i) + 2 ≤ 10 := by
  by_cases h : (chart d).symm i = 1
  · have p : chart d 1 = i := by rw [← h,Equiv.apply_symm_apply]
    have e := pr d (by rwa [p])
    rw [h,e]
    decide
  simp [Trim.capacity,h]

theorem trim_rim (d : UnitDisk P sel) (i : Fin 3) :
    Few (fun z : UnitDisk P sel × Trim.Panel =>
      use26 (.inr z) (.inl (socket sel d i))) (Trim.capacity (g d) ((chart d).symm i)+2) := by
  have a := L.trim_count special sel order chart C count g d _
    (Trim.rim_bound (g d) ((chart d).symm i))
  simpa only [trimPoint,Equiv.apply_symm_apply] using a

theorem trim_inner (d : UnitDisk P sel) (i : Option Trim.Index) :
    Few (fun f => use26 f (.inr (d,i))) 26 := by
  apply Few.split (n:=0) (m:=26)
  · exact Few.none (fun _ t => t)
  exact L.trim_count special sel order chart C count g d _ (Trim.inner_bound (g d) i)

end VertexDecision.Cap.Outline

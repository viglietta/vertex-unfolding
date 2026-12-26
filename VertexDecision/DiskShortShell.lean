import VertexDecision.DiskAllocation
import VertexDecision.DiskShortMap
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

abbrev ShortV (V P B : Type) (sel : Nonroot r → Fin 3) :=
  CoreV V P B sel ⊕ UnitDisk P sel × Option ShortBand.Index

abbrev ShortF (U P : Type) (sel : Nonroot r → Fin 3) :=
  CoreF U P sel ⊕ UnitDisk P sel × ShortBand.Panel

def shortPoint (d : UnitDisk P sel) : ShortBand.Pt → ShortV V P B sel
  | .inl i => .inl (socket sel d (chart d i))
  | .inr i => .inr (d,i)

def shortUses : ShortF U P sel → ShortV V P B sel → Prop
  | .inl f, .inl x => L.coreUses special sel order C count f x
  | .inl _, .inr _ => False
  | .inr (d,f), v => ∃ i, ShortBand.has (g d) f i ∧ shortPoint sel chart d i = v

omit [Fintype P] [Fintype T] in
theorem shortPoint_inj {d e : UnitDisk P sel} {i j : ShortBand.Pt}
    (eq : shortPoint (V:=V) (B:=B) sel chart d i = shortPoint sel chart e j) :
    d = e ∧ i = j := by
  rcases i with a|a <;> rcases j with b|b <;> simp [shortPoint,socket] at eq
  · obtain ⟨h,rfl⟩ := eq
    exact ⟨rfl,congrArg Sum.inl ((chart d).injective h)⟩
  exact ⟨eq.1,congrArg Sum.inr eq.2⟩

local notation "use22" => L.shortUses special sel order chart C count g

theorem short_count (d : UnitDisk P sel) (i : ShortBand.Pt) {k : ℕ}
    (a : Few (fun f => ShortBand.has (g d) f i) k) :
    Few (fun z : UnitDisk P sel × ShortBand.Panel =>
      use22 (.inr z) (shortPoint sel chart d i)) k := by
  apply a.map (fun f => (d,f))
  rintro ⟨e,f⟩ ⟨j,h,eq⟩
  obtain ⟨rfl,rfl⟩ := shortPoint_inj sel chart eq
  exact ⟨f,h,rfl⟩

theorem short_size [Fintype V] [Fintype B] (n : ℕ)
    (plates : ∀ u, Flags.mass (C.plate u) ≤ n) (f : ShortF U P sel) :
    Flags.mass (use22 f) ≤ max n 8 := by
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
  exact (ShortBand.arity (g d) f).map (shortPoint sel chart d) (fun _ h => h)

theorem short_rim (d : UnitDisk P sel) (i : Fin 3) :
    Few (fun z : UnitDisk P sel × ShortBand.Panel =>
      use22 (.inr z) (.inl (socket sel d i))) (ShortBand.capacity (g d) ((chart d).symm i)+2) := by
  have a := L.short_count special sel order chart C count g d _
    (ShortBand.rim_bound (g d) ((chart d).symm i))
  simpa only [shortPoint,Equiv.apply_symm_apply] using a

theorem short_inner (d : UnitDisk P sel) (i : Option ShortBand.Index) :
    Few (fun f => use22 f (.inr (d,i))) 22 := by
  apply Few.split (n:=0) (m:=22)
  · exact Few.none (fun _ t => t)
  exact L.short_count special sel order chart C count g d _ (ShortBand.inner_bound (g d) i)

theorem short_old (v : CoreV V P B sel)
    (old : ∀ d i, v ≠ socket sel d i)
    (q : Few (fun f => L.coreUses special sel order C count f v) 25) :
    Few (fun f => use22 f (.inl v)) 25 := by
  apply Few.split (n:=25) (m:=0) q
  apply Few.none
  rintro ⟨d,f⟩ ⟨i|i,_,e⟩
  · exact old d (chart d i) (Sum.inl.inj e.symm)
  cases e

end VertexDecision.Cap.Outline

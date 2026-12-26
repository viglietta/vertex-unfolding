import VertexDecision.DiskTrimShell
import VertexDecision.DiskCoreRoof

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

local notation "use26" => L.trimUses special sel order chart C count g

theorem trim_high (pr : L.Priority special sel order chart g)
    (i : Fin 3) (d : UnitDisk P sel) :
    Few (fun f => use26 f (.inl (socket sel d i))) 27 := by
  have a := L.trim_rim special sel order chart C count g d i
  rcases L.core_high special sel order (standard sel) C count i d with ⟨⟨p,h⟩,q⟩|q
  · have le : L.demand special sel order (i,d) ≤ 7 := by
      have e : ((L.wall (some p)).1,along (interior (L.wall (some p)).2)) =
          ((i,d) : Address P sel) := Sum.inr.inj h
      rw [← e]
      exact L.demand_wall special sel order p
    exact Few.split (n:=17) (m:=10) q
      (a.weaken (L.trim_priority special sel order chart g pr d i le))
  have mx : Trim.capacity (g d) ((chart d).symm i) + 2 ≤ 13 :=
    (by decide : ∀ u v, Trim.capacity u v + 2 ≤ 13) _ _
  exact Few.split (n:=14) (m:=13) q (a.weaken mx)

theorem trim_old (v : CoreV V P B sel)
    (old : ∀ d i, v ≠ socket sel d i)
    (q : Few (fun f => L.coreUses special sel order C count f v) 27) :
    Few (fun f => use26 f (.inl v)) 27 := by
  apply Few.split (n:=27) (m:=0) q
  apply Few.none
  rintro ⟨d,f⟩ ⟨i|i,_,e⟩
  · exact old d (chart d i) (Sum.inl.inj e.symm)
  cases e

omit [Fintype P] [Fintype T] in
theorem trim_plan (rim : Bool → P → Fin 3) (which : Ordinary P sel → Row → Bool → Bool) :
    ∃ (cut : UnitDisk P sel → Fin 3)
      (f : ∀ d, L.Requests special rim sel order which d → Trim.Index),
      L.Priority special sel order chart cut ∧
      ∀ d, Function.Injective (f d) ∧ ∀ e,
        let k := (L.visit special rim sel order which e.val).1
        chart d (Trim.orig (cut d) (f d e)) = k ∧
        chart d (Trim.orig (cut d) (Trim.next (f d e))) = k := by
  choose cut f p a using
    fun d => L.allocate26 special rim sel order which d (chart d)
  exact ⟨cut,f,p,a⟩

end VertexDecision.Cap.Outline

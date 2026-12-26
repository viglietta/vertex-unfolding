import VertexDecision.RimMatch
import VertexDecision.DiskTrimBuild
import VertexDecision.DiskTrimOrder

namespace VertexDecision.SectorOrder
open DiskSection

theorem match_slots {X : Type} {key : X → Fin 3} {chart : Equiv.Perm (Fin 3)}
    {cut : Fin 3} {f : X → Trim.Index} (inj : Function.Injective f)
    (assigned : ∀ e, chart (Trim.orig cut (f e)) = key e ∧
      chart (Trim.orig cut (Trim.next (f e))) = key e)
    (L : X → ℕ) (R : Trim.Index → ℕ) :
    ∃ y : X → Trim.Index, Function.Injective y ∧ Set.range y = Set.range f ∧
      (∀ e, chart (Trim.orig cut (y e)) = key e ∧
        chart (Trim.orig cut (Trim.next (y e))) = key e) ∧ ClearPairs key L (R ∘ y) := by
  let _ := Fintype.ofInjective f inj
  obtain ⟨σ,same,ok⟩ := arrange key L (R ∘ f)
  refine ⟨f ∘ σ,inj.comp σ.injective,?_,fun e => ?_,ok⟩
  · ext i
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨σ x,rfl⟩
    rintro ⟨x,rfl⟩
    exact ⟨σ.symm x,congrArg f (σ.apply_symm_apply x)⟩
  exact (same e) ▸ assigned (σ e)

end VertexDecision.SectorOrder

namespace VertexDecision.Cap.Pins.StripCore
open Outline DiskSection SectorOrder
variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Req" => A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which

noncomputable def rimLabel (d : Disk) (e : Req d) :=
  (A.strip.visit A.sideLabel Parameters.tipIndex c.sel c.order c.which e.val).1

def SortedSeats (b : Batch Disk) (g : Disk → Fin 3) :=
  ∀ (L : ∀ d, Req d → ℕ) (R : Disk → Trim.Index → ℕ),
    ∃ f : ∀ d, Req d → Trim.Index, ∀ d, Function.Injective (f d) ∧
      (∀ e, b.sort d (Trim.orig (g d) (f d e)) = c.rimLabel d e ∧
        b.sort d (Trim.orig (g d) (Trim.next (f d e))) = c.rimLabel d e) ∧
      ClearPairs (c.rimLabel d) (L d) (R d ∘ f d)

variable {c} {b : Batch (UnitDisk A.WallIndex c.sel)} {g : UnitDisk A.WallIndex c.sel → Fin 3}

theorem TrimSeats.sorted (seats : c.TrimSeats b g) : c.SortedSeats b g := by
  obtain ⟨f,p⟩ := seats
  intro L R
  choose y h _ k m using fun d =>
    match_slots (key:=c.rimLabel d) (chart:=b.sort d) (cut:=g d) (p d).1 (p d).2 (L d) (R d)
  exact ⟨y,fun d => ⟨h d,k d,m d⟩⟩

end VertexDecision.Cap.Pins.StripCore

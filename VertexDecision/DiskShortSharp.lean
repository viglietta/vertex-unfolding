import VertexDecision.DiskHigh26
import VertexDecision.DiskShortDegree
noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Patch
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 500000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    {G : Links T (Nonroot r)}

variable [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)

local notation "use22" => L.shortUses special sel order chart C count g

private theorem base_seventeen (hit : L.Hits G sel) (p : P) (ne : p ≠ special) :
    let s := L.wall (some p)
    ∃ f : Option (Fin 8 × Bool) → CoreF U P sel, Function.Injective f ∧
      ∀ j, L.coreUses special sel order C count (f j)
        (socket sel (along (interior s.2)) s.1) := by
  obtain ⟨f,inj,h⟩ := L.wall_seventeen special sel order hit p ne
  let e := shellEquiv (U:=U) special sel
  have pieces (x : Piece P sel) : ∃ z, e (.inl (.inl x)) = .inl z := by
    rcases x with (a|p)|⟨k,c⟩ <;> exact ⟨_,rfl⟩
  choose k eq using fun j => pieces (f j)
  refine ⟨k,?_,?_⟩
  · intro i j same
    exact inj (Sum.inl.inj (Sum.inl.inj (e.injective (by rw [eq i,eq j,same]))))
  intro i
  unfold coreUses shellUses
  rw [show (shellEquiv (U:=U) special sel).symm (.inl (k i)) = .inl (.inl (f i)) from
    e.symm_apply_eq.mpr (eq i).symm]
  exact h i

theorem wall_short_lower (hit : L.Hits G sel) (p : P) (ne : p ≠ special)
    (d : UnitDisk P sel) (i : Fin 3)
    (ed : along (interior (L.wall (some p)).2) = d) (ei : (L.wall (some p)).1 = i)
    {n : ℕ} (q : Few (fun f => use22 f (.inl (socket sel d i))) n) :
    17 + (ShortBand.capacity (g d) ((chart d).symm i) + 2) ≤ n := by
  subst d i
  let s := L.wall (some p)
  let d : UnitDisk P sel := along (interior s.2)
  let i := (chart d).symm s.1
  let t := Finset.univ.filter (fun j => ShortBand.sees (g d) j i)
  obtain ⟨f,inj,h⟩ := L.base_seventeen special sel order C count hit p ne
  let a : Option (Fin 8 × Bool) ⊕ (↥t) → ShortF U P sel
    | .inl u => .inl (f u)
    | .inr j => .inr (d,ShortBand.side j.val)
  have one : Function.Injective a := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (inj (Sum.inl.inj e))
    · contradiction
    · contradiction
    exact congrArg Sum.inr (Subtype.ext (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj e)).2).2)
  obtain ⟨b,k,m⟩ := q
  have all (x) : a x ∈ b := by
    apply m
    rcases x with x|j
    · exact h x
    refine ⟨.inl i,⟨rfl,(Finset.mem_filter.mp j.property).2⟩,?_⟩
    simp only [shortPoint,i,Equiv.apply_symm_apply]
    rfl
  have le := Fintype.card_le_of_injective (fun x => (⟨a x,all x⟩ : b))
    (fun _ _ e => one (congrArg Subtype.val e))
  rw [Fintype.card_coe,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,
    show t.card = _ from ShortBand.rim_size (g d) i] at le
  exact le.trans k

theorem pair_blocks_24 (hit : L.Hits G sel) (p q : P) (np : p ≠ special)
    (nq : q ≠ special) (neq : p ≠ q) (tile : (L.wall (some p)).2 = (L.wall (some q)).2) :
    let d : UnitDisk P sel := along (interior (L.wall (some q)).2)
    ∃ i, ¬Few (fun f => use22 f (.inl (socket sel d i))) 24 := by
  let d : UnitDisk P sel := along (interior (L.wall (some q)).2)
  let i := (L.wall (some p)).1
  let j := (L.wall (some q)).1
  have ne : i ≠ j := fun e => neq (Option.some.inj (L.wall_injective (Prod.ext e tile)))
  have lim := L.wall_short_lower special sel order chart C count g hit
  have small : ∀ a b, 17 + (ShortBand.capacity a b + 2) ≤ 24 → b = 1 := by decide
  change ∃ i, ¬Few (fun f => use22 f (.inl (socket sel d i))) 24
  by_contra! bad
  have x := small _ _ (lim p np d i (by rw [tile]) rfl (bad i))
  have y := small _ _ (lim q nq d j rfl rfl (bad j))
  exact ne ((chart d).symm.injective (x.trans y.symm))

end VertexDecision.Cap.Outline

namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)
    (special : A.WallIndex) (sel : Nonroot A.strip.root → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)
    {G : Links A.Tile (Nonroot A.strip.root)}

local notation "Pt" => ShortV (Low (R:=R)) A.WallIndex A.Bottom sel
local notation "uses" => A.strip.shortUses special sel order chart A.stripBase A.tile_count
  (A.strip.scheme sel chart)

theorem exactly_twenty_five (hit : A.strip.Hits G sel) :
    (∀ v : Pt, Flags.mass (fun f => uses f v) ≤ 25) ∧
    ∃ v : Pt, Flags.mass (fun f => uses f v) = 25 := by
  have le := A.at_most_twenty_five special sel order chart hit
  obtain ⟨p,q,np,nq,ne,eq⟩ := A.strip_pair special
  obtain ⟨i,a⟩ := A.strip.pair_blocks_24 special sel order chart A.stripBase A.tile_count
    (A.strip.scheme sel chart) hit p q np nq ne eq
  refine ⟨le, .inl (socket sel (Cap.along (interior (A.strip.wall (some q)).2)) i),
    Nat.le_antisymm (le _) ?_⟩
  exact Nat.lt_of_not_ge (fun b => a (Few.mass.mpr b))

end
end VertexDecision.Cap.Pins

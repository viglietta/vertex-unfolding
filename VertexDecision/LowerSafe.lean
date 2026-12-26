import VertexDecision.LowerRails

noncomputable section
namespace VertexDecision

namespace Slice
open Flare Plane Filter _root_.Topology

variable {V : Type} {Y : V → V2} {S T : Set V}

def Strict (Y : V → V2) (S T : Set V) :=
  ∃ n : V2, ∃ c : ℝ, (∀ x ∈ S, c < dot2 n (Y x)) ∧ ∀ x ∈ T, dot2 n (Y x) < c

theorem Strict.pieces (h : Strict Y S T) : Separate Y S T := by
  obtain ⟨n,c,l,r⟩ := h
  have e : Axis Y S T ∅ := ⟨_,linear n c,
    fun i a => ⟨(sub_pos.mpr (l i a)).le,fun q => ((sub_pos.mpr (l i a)).ne' q).elim⟩,
    fun i a => ⟨(sub_neg.mpr (r i a)).le,fun q => ((sub_neg.mpr (r i a)).ne q).elim⟩⟩
  exact e.meets (fun _ h => h.elim) (fun _ h => h.elim)

theorem open_finite {P : V → Prop} {I : Type} {L : Filter I} [Finite V]
    {Q : I → V → Prop} (h : ∀ x, P x → ∀ᶠ i in L, Q i x) :
    ∀ᶠ i in L, ∀ x, P x → Q i x := by
  refine eventually_all.mpr fun x => ?_
  by_cases p : P x
  · exact (h x p).mono fun _ m _ => m
  · exact Eventually.of_forall fun _ e => (p e).elim

theorem Strict.keep {I : Type} {L : Filter I} [Finite V] {Z : I → V → V2}
    (h : Strict Y S T) (t : ∀ v, Tendsto (fun i => Z i v) L (𝓝 (Y v))) :
    ∀ᶠ i in L, Strict (Z i) S T := by
  obtain ⟨n,c,l,r⟩ := h
  have dot (v) : Tendsto (fun i => dot2 n (Z i v)) L (𝓝 (dot2 n (Y v))) :=
    ((t v).fst_nhds.const_mul _).add ((t v).snd_nhds.const_mul _)
  have left : ∀ᶠ i in L, ∀ x ∈ S, c < dot2 n (Z i x) :=
    open_finite fun _ hx => (dot _).eventually (lt_mem_nhds (l _ hx))
  have right : ∀ᶠ i in L, ∀ x ∈ T, dot2 n (Z i x) < c :=
    open_finite fun _ hx => (dot _).eventually (gt_mem_nhds (r _ hx))
  exact (left.and right).mono fun _ k => ⟨n,c,k⟩

theorem keep_turn {I : Type} {L : Filter I} {Z : I → V → V2} {u v w : V}
    (t : ∀ v, Tendsto (fun i => Z i v) L (𝓝 (Y v)))
    (e : 0 < Cell.turn (Y u) (Y v) (Y w)) :
    ∀ᶠ i in L, 0 < Cell.turn (Z i u) (Z i v) (Z i w) := by
  have a := (t v).sub (t u)
  have b := (t w).sub (t u)
  exact ((a.fst_nhds.mul b.snd_nhds).sub
    (a.snd_nhds.mul b.fst_nhds)).eventually (lt_mem_nhds e)

end Slice

namespace Cap.Pins
open Flare Plane Slice Yard Filter _root_.Topology
open Plates hiding ground low

variable {U K R : Type} (A : Pins U K R)

structure Far (Y : A.Yard → V2) : Prop where
  distant : ∀ u v, u ≠ v → Disjoint (A.footprint u) (A.footprint v) →
    Strict Y (A.group u) (A.group v)
  absent : ∀ u v, v.2 ≠ 0 → ¬A.plates.uses u (A.plates.ground v) →
    Strict Y (A.group u) (A.panel v)
  far : ∀ v w : Belt R, v.2 ≠ 0 → w.2 ≠ 0 → A.plates.ground v ≠ A.plates.ground w →
    Strict Y (A.panel v) (A.panel w)

def Safe (Y : A.Yard → V2) := A.Far Y ∧ ∀ x, A.SideTests Y x

def packed (X : A.Bottom → V2) (Y : Belt R → V2) : A.Yard → V2
  | .inl b => X b
  | .inr (.inl v) => Y v
  | .inr (.inr (v,b,_)) => Y (if b then A.plates.march v else v)

variable {A} {Y : A.Yard → V2} {I : Type} {L : Filter I} {Z : I → A.Yard → V2}

theorem Far.remote (h : A.Far Y) : A.Remote Y :=
  ⟨fun u v n d => (h.distant u v n d).pieces,fun u v n d => (h.absent u v n d).pieces,
    fun v w a b c => (h.far v w a b c).pieces⟩

variable [Fintype U] [Fintype R]

theorem Far.keep (h : A.Far Y) (t : ∀ v, Tendsto (fun i => Z i v) L (𝓝 (Y v))) :
    ∀ᶠ i in L, A.Far (Z i) := by
  classical
  let : Fintype A.Bottom := Fintype.ofSurjective _ A.point_onto
  have a : ∀ᶠ i in L, ∀ u v, u ≠ v → Disjoint (A.footprint u) (A.footprint v) →
      Strict (Z i) (A.group u) (A.group v) := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    by_cases g : u ≠ v ∧ Disjoint (A.footprint u) (A.footprint v)
    · exact ((h.distant _ _ g.1 g.2).keep t).mono fun _ k _ _ => k
    · exact Eventually.of_forall fun _ p q => (g ⟨p,q⟩).elim
  have b : ∀ᶠ i in L, ∀ u v, v.2 ≠ 0 → ¬A.plates.uses u (A.plates.ground v) →
      Strict (Z i) (A.group u) (A.panel v) := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    by_cases g : v.2 ≠ 0 ∧ ¬A.plates.uses u (A.plates.ground v)
    · exact ((h.absent _ _ g.1 g.2).keep t).mono fun _ k _ _ => k
    · exact Eventually.of_forall fun _ p q => (g ⟨p,q⟩).elim
  have c : ∀ᶠ i in L, ∀ v w : Belt R, v.2 ≠ 0 → w.2 ≠ 0 →
      A.plates.ground v ≠ A.plates.ground w → Strict (Z i) (A.panel v) (A.panel w) := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    by_cases g : u.2 ≠ 0 ∧ v.2 ≠ 0 ∧ A.plates.ground u ≠ A.plates.ground v
    · exact ((h.far _ _ g.1 g.2.1 g.2.2).keep t).mono fun _ k _ _ _ => k
    · exact Eventually.of_forall fun _ p q d => (g ⟨p,q,d⟩).elim
  filter_upwards [a,b,c] with i p q r
  exact ⟨p,q,r⟩

theorem Safe.keep (h : A.Safe Y) (t : ∀ v, Tendsto (fun i => Z i v) L (𝓝 (Y v))) :
    ∀ᶠ i in L, A.Safe (Z i) := by
  classical
  let : Fintype A.Bottom := Fintype.ofSurjective _ A.point_onto
  refine (h.1.keep t).and (eventually_all.mpr fun x => ?_)
  have e := h.2 x
  have a : ∀ᶠ i in L, ∀ z ∈ A.other x, 0 < Cell.turn (Z i (A.footAt x))
      (Z i (A.footAt (A.along x))) (Z i z) := open_finite fun z m => keep_turn t (e.base z m)
  have b : ∀ᶠ i in L, ∀ z ∈ A.other x, 0 < Cell.turn (Z i (A.footAt x))
      (Z i (low A (x,0))) (Z i z) := open_finite fun z m => keep_turn t (e.head z m)
  have c : ∀ᶠ i in L, ∀ z ∈ A.other x, 0 < Cell.turn (Z i (low A (x,1)))
      (Z i (A.footAt (A.along x))) (Z i z) := open_finite fun z m => keep_turn t (e.tail z m)
  filter_upwards [a,b,c] with i p q r
  exact ⟨p,q,r⟩

end Cap.Pins
end VertexDecision

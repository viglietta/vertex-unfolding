import VertexDecision.UniversalSouthTile

noncomputable section
namespace VertexDecision.Universal.South
open Flare Tilt Cap UniversalWrite Branches Filter _root_.Topology
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K : Type} {A : Kit U K} {i : U} {b : U → Bool}
    {s : U → Stage} {f : U → V2 → V2} {C : A.Flag → V2}

structure Side (A : Kit U K) (i : U) (b : U → Bool) : Prop where
  shape : Ends (A.list i)
  same : b i = false

namespace Side
variable (w : Side A i b)

def first : A.Flag := ⟨i,0,w.shape.left⟩

def second : A.Flag := ⟨i,jump,w.shape.right⟩

theorem line {r : List V2} (h : Lock.Plate.Perimeter r) (e : Ends r) :
    Lock.Plate.StrictSide (Lock.Plate.corners r) 0 jump := by
  obtain ⟨l,rfl⟩ := e.1
  obtain ⟨_,_,v⟩ := h.circuit
  exact v.1

theorem next [Fintype U] [Fintype K] [Nonempty U] : (A.pins.reorient b).along w.first = w.second := by
  rw [Pins.next_corner,show b (A.pins.owner w.first) = false from w.same,ite_eq_right (by decide)]
  have d : (A.ring i).around ⟨0,w.shape.left⟩ = ⟨jump,w.shape.right⟩ :=
    (A.ring i).follows _ _ (line (A.ring i) w.shape)
  exact congrArg (fun z => (⟨i,z⟩ : A.Flag)) d

def Ready (z : A.Flag → V2) : Prop :=
  z w.second = z w.first + jump ∧
    ∀ a, a ≠ w.first →
      (z w.second).2 ≤ (z a).2 ∧ (a.1 ≠ i → (z w.second).2 < (z a).2)

theorem prepared {z : A.Flag → V2}
    (localpos : ∀ y : Lock.Plate.Corner (A.list i), z ⟨i,y⟩ = z w.first + y.val)
    (away : ∀ a, a.1 ≠ i → (z w.second).2 < (z a).2) : w.Ready z := by
  refine ⟨localpos ⟨jump,w.shape.right⟩,fun a ne => ⟨?_,away a⟩⟩
  by_cases g : a.1 = i
  · rcases a with ⟨j,y⟩
    change j = i at g
    subst j
    have p : y.val ≠ 0 := by
      intro e
      have z : y = ⟨0,w.shape.left⟩ := Subtype.ext e
      exact ne (congrArg (fun z => (⟨i,z⟩ : A.Flag)) z)
    have u := (w.shape.2 _ y.property).resolve_left p
    rw [localpos,show z w.second = _ from localpos ⟨jump,w.shape.right⟩]
    exact add_le_add le_rfl u
  exact (away a g).le

theorem open_side [Fintype U] [Fintype K] [Nonempty U]
    (prep : (A.pins.reorient b).SetUp C s (Imprint.flagAt A f))
    (pause : s i = .fixed)
    (shift : ∀ z, f i z = f i 0 + z)
    (height : (f i 0).2 + 7/8 < -25604 + 1/2)
    (safe : ∀ j, j ≠ i → High ((A.pins.reorient b).marks (Imprint.flagAt A f) j)) :
    ∃ z, (A.pins.reorient b).Clean C z ∧ w.Ready z := by
  let P := A.pins.reorient b
  let g := Imprint.flagAt A f
  have e (a : A.Flag) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      a.1 ≠ i → -25604 + 1/2 < (P.motion s g t a).2 := by
    by_cases ne : a.1 ≠ i
    · have q : -25604 + 1/2 < (P.motion s g 0 a).2 := by
        rw [P.motion_zero]
        exact safe a.1 ne _ ⟨a,rfl,rfl⟩
      exact (((P.motion_cont s g a).snd.eventually (lt_mem_nhds q)).filter_mono
        nhdsWithin_le_nhds).mono (fun _ z _ => z)
    exact Eventually.of_forall fun _ d => (ne d).elim
  have close := eventually_all.mpr fun i => (s i).works_near (show (0:ℝ) < 1 by norm_num)
  obtain ⟨t,r,u,k⟩ := (prep.polished.and
    ((close.filter_mono nhdsWithin_le_nhds).and (eventually_all.mpr e))).exists
  have keep (z : Lock.Plate.Corner (A.list i)) : P.motion s g t ⟨i,z⟩ = f i 0 + z.val := by
    change (s i).pose t (f i z.val) = _
    rw [pause]
    exact shift _
  refine ⟨P.motion s g t,r _ u,w.prepared (fun y => ?_) (fun a ne => ?_)⟩
  · rw [keep,show P.motion s g t w.first = _ from keep ⟨0,w.shape.left⟩,add_zero]
  rw [show P.motion s g t w.second = _ from keep ⟨jump,w.shape.right⟩]
  exact height.trans (k a ne)

end Side
end VertexDecision.Universal.South

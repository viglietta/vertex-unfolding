import VertexDecision.DiskShortCycle

noncomputable section
namespace VertexDecision
open Flare Relation

theorem Circuit.short_pull {A B : Type} {p : A → Prop} {q : B → Prop}
    {R : A → A → Prop} {S : B → B → Prop} (h : Circuit q S) (f : A → B)
    (inj : Function.Injective f) (face : ∀ b, q b ↔ ∃ a, p a ∧ f a = b)
    (edge : ∀ x y, S (f x) (f y) ↔ R x y) : Circuit p R := by
  have own (x : A) : q (f x) ↔ p x := by
    refine ⟨?_,fun a => (face _).mpr ⟨x,a,rfl⟩⟩
    intro a
    obtain ⟨j,b,e⟩ := (face _).mp a
    exact inj e ▸ b
  constructor
  · obtain ⟨x,a⟩ := h.occupied
    obtain ⟨y,b,_⟩ := (face x).mp a
    exact ⟨y,b⟩
  · intro x a
    obtain ⟨u,v,diff,all⟩ := h.two (f x) ((own x).mpr a)
    obtain ⟨l,_,rfl⟩ := (face u).mp ((all u).mpr (.inl rfl)).2
    obtain ⟨r,_,rfl⟩ := (face v).mp ((all v).mpr (.inr rfl)).2
    refine ⟨l,r,fun e => diff (congrArg f e),?_⟩
    intro y
    simpa only [edge,own,inj.eq_iff] using all (f y)
  intro x y a b
  have recover (z : B) (u : ReflTransGen (fun i j => S i j ∧ q i ∧ q j) (f x) z) :
      ∃ k, f k = z ∧ ReflTransGen (fun i j => R i j ∧ p i ∧ p j) x k := by
    induction u with
    | refl => exact ⟨x,rfl,.refl⟩
    | tail _ t ih =>
      obtain ⟨i,rfl,r⟩ := ih
      obtain ⟨j,m,rfl⟩ := (face _).mp t.2.2
      exact ⟨j,rfl,.tail r ⟨(edge i j).mp t.1,(own i).mp t.2.1,m⟩⟩
  obtain ⟨i,e,t⟩ := recover (f y) (h.boundary _ _ ((own x).mpr a) ((own y).mpr b))
  exact inj e ▸ t

namespace Cap.Outline
open DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)

local notation "E26" => L.shortEdge special sel order chart C count g
local notation "U26" => L.shortUses special sel order chart C count g

variable (sides : ∀ u, Circuit (C.plate u) (Walls.sole C))
include sides

theorem short_circuit (f : ShortF U P sel) : Circuit (U26 f) E26 := by
  rcases f with f|⟨d,p⟩
  · have cycle := L.face_cycle special sel order (standard sel) C count sides (.inl f)
    have base := cycle.short_pull (original sel) (original_inj sel)
      (L.shell_original special sel order (standard sel) C count f)
      (L.old_edges_iff special sel order (standard sel) C count)
    refine base.map Sum.inl Sum.inl_injective ?_
      (L.short_edge_core special sel order chart C count g)
    rintro (x|x)
    · exact ⟨fun a => ⟨x,a,rfl⟩,fun ⟨_,b,e⟩ => (Sum.inl.inj e) ▸ b⟩
    exact ⟨fun h => False.elim h,fun ⟨_,_,e⟩ => by cases e⟩
  exact (ShortBand.circuit (g d) p).map (shortPoint sel chart d)
    (fun _ _ e => (shortPoint_inj sel chart e).2) (fun _ => Iff.rfl)
    (L.short_edge_local special sel order chart C count g d)

theorem short_twoSides (x : ShortV V P B sel) (f : ShortF U P sel) :
    U26 f x → ExactlyTwo (fun y => E26 x y ∧ U26 f y) :=
  (L.short_circuit special sel order chart C count g sides f).two x

theorem short_boundary (f : ShortF U P sel) (x y : ShortV V P B sel) :
    U26 f x → U26 f y → ReflTransGen (fun a b => E26 a b ∧ U26 f a ∧ U26 f b) x y :=
  (L.short_circuit special sel order chart C count g sides f).boundary x y

end Cap.Outline
end VertexDecision

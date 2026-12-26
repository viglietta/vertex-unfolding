import VertexDecision.UniversalSweepPlan
import VertexDecision.UniversalFabricIndexed

noncomputable section
namespace VertexDecision.Universal.Travel
open Flare Tilt Cap Relation Decor
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {L : ℚ}
    {r : Rims flip}

theorem Plan.realize [Fintype F] [Nonempty F]
    (p : Plan r L) (c : Exclusive.Clear D.pins)
    (o : F) {a : Sound D} (t : D.graph.Tree) (big : 40000 ≤ L) (d : ℕ)
    (s : Seating r a L) (eq : ∀ w, s.size w = Fabric.factor L)
    {root : F} (path : ∀ i, ReflTransGen (Via D p.enter) root i) :
    let A := s.full o t c big d
    ∃ (P : A.pins.Ancestry) (C : A.Flag → P2) (w : Face D d → ℝ),
      P.root = .inl root ∧ A.Scaled (real2 ∘ C) ∧ Pins.Prototype P C w := by
  obtain ⟨g,h,_⟩ := p.orient c path
  obtain ⟨P,k,w⟩ := g.assemble o a t big d (s.scale d) h
    (fun _ => rfl) (fun q => congrArg (· ^ 2) (eq q.1))
  exact ⟨P,_,_,k,w⟩

def Projection (_D : Board F) (xs : F → List V2) (old : F → XY → V2)
    (l : ∀ i, Profile (xs i)) (k : Pin F) :=
  (l k.src).limit (old k.src k.left) ≤ (l k.dst).width ∧
  (l k.dst).limit (old k.dst k.right) ≤ (l k.src).width

variable [Fintype F] [DecidableEq F] {xs : F → List V2} {old : F → XY → V2}
    {l : ∀ i, Profile (xs i)} (p : Printer.PrintOrder D)

theorem numbered {f : F → XY → Prop} {i j : F} (e : Via D f i j) :
    Via p.data.D (fun a => f (p.rank.symm a)) (p.rank i) (p.rank j) := by
  obtain ⟨k,h,q⟩ := e
  refine ⟨k.map p.rank,List.mem_map.mpr ⟨k,p.pin_eq.mem_iff.mpr h,rfl⟩,?_⟩
  rcases q with ⟨rfl,rfl,u⟩|⟨rfl,rfl,u⟩
  · refine .inl ⟨rfl,rfl,?_⟩
    simpa only [Pin.map,Equiv.symm_apply_apply] using u
  refine .inr ⟨rfl,rfl,?_⟩
  simpa only [Pin.map,Equiv.symm_apply_apply] using u

theorem numbered_path {f : F → XY → Prop} {root : F}
    (e : ∀ v, ReflTransGen (Via D f) root v) (j : Fin p.data.n) :
    ReflTransGen (Via p.data.D (fun a => f (p.rank.symm a))) (p.rank root) j := by
  obtain ⟨i,rfl⟩ := p.rank.surjective j
  induction e i with
  | refl => exact .refl
  | tail _ g h => exact h.tail (numbered p g)

theorem numbered_pin (a : ∀ k ∈ D.pins, Projection D xs old l k)
    (k : Pin (Fin p.data.n)) (h : k ∈ p.data.D.pins) :
    Projection p.data.D (fun i => xs (p.rank.symm i)) (fun i => old (p.rank.symm i))
      (fun i => l (p.rank.symm i)) k := by
  obtain ⟨q,b,rfl⟩ := List.mem_map.mp h
  change Projection p.data.D _ _ _ (q.map p.rank)
  let val (i : F) (x : XY) := (l i).limit (old i x)
  let size (i : F) := (l i).width
  change val (p.rank.symm (p.rank q.src)) q.left ≤ size (p.rank.symm (p.rank q.dst)) ∧
    val (p.rank.symm (p.rank q.dst)) q.right ≤ size (p.rank.symm (p.rank q.src))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact a q (p.pin_eq.mem_iff.mp b)

end VertexDecision.Universal.Travel

import VertexDecision.UniversalFabricWeave
import VertexDecision.UniversalDecorOrder

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 260000
set_option maxRecDepth 4096
set_option Elab.async false

open Printer (PrintOrder sourceOrder supply)
open Bloom.Search.Binary.Gen Complexity
open VertexDecision.Universal.Lattice.Time.SourceTable (pos)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {F : Type} [Fintype F] [DecidableEq F] {D : Board F} {u : ℤ} {i : F} {L : ℚ}
  {flag : F → Bool}

theorem printed_slot (p : PrintOrder D) {j : Fin p.data.n} {x : XY}
    (hx : (j,x) ∈ Exclusive.slots p.data.D.pins) :
    (p.rank.symm j,x) ∈ Exclusive.slots D.pins := by
  obtain ⟨q,h,k⟩ := Exclusive.slot_iff.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  refine Exclusive.slot_iff.mpr ⟨v,p.pin_eq.mem_iff.mp hv,?_⟩
  rcases k with k|k
  · change (j,x) = (p.rank v.src,v.left) at k
    rw [(Prod.mk.inj k).1,(Prod.mk.inj k).2,Equiv.symm_apply_apply]
    exact .inl rfl
  change (j,x) = (p.rank v.dst,v.right) at k
  rw [(Prod.mk.inj k).1,(Prod.mk.inj k).2,Equiv.symm_apply_apply]
  exact .inr rfl

def Links.index (b : Links D u flag) (p : PrintOrder D) :
    Links p.data.D u (Decor.rankedRole p flag) where
  part _ e := b.part _ e
  picked _ e x hx := b.picked _ e x (printed_slot p hx)

def Outline.index (p : PrintOrder D) {j : Fin p.data.n} (c : Outline D u (p.rank.symm j)) :
    Outline p.data.D u j where
  rim := c.rim
  origin := c.origin
  rich := c.rich
  zero := c.zero
  bound := c.bound
  core := c.core
  prior x hx := c.prior x (printed_slot p hx)

def printed (x : Word) : Links (supply x).D (Lattice.Time.SourceTable.scale x)
    (Decor.powered x) :=
  Links.index (p:=sourceOrder x) (flag:=Decor.active)
    (connectors (pos x) (Lattice.Time.SourceTable.grid x).equations)

def staged (x : Word) (big : (40000:ℚ) ≤ L) (sense : Fin (supply x).n → Bool)
    (rest : ∀ i, Decor.powered x i = false →
      Outline (supply x).D (Lattice.Time.SourceTable.scale x) i) : Decor.Rims (Decor.select x) :=
  (printed x).rims (pos x) big sense rest (Decor.printed x) (Printer.tree x)
    (Decor.unique_slots x) _ (fun w => (Decor.selected x w).1)

omit [Fintype F] [DecidableEq F] in
theorem Links.packed (b : Links D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
    (sense : F → Bool) (rest : ∀ i, flag i = false → Outline D u i)
    (a : Decor.Sound D) (t : D.graph.Tree) (c : Exclusive.Clear D.pins)
    (flip : Decor.Weld D → Bool) (run : ∀ w, flag (Decor.main flip w false) = true) (m : ℕ) :
    let q := b.rims hu big sense rest a t c flip run
    (∀ i : Decor.Face D m, (Decor.outline (q.base c) L m i).length ≤ 10) ∧
    (∀ i, 0 ∈ Lock.Plate.corners (q.rim i)) ∧
    (∀ i, ∀ z ∈ D.corners i, q.old i z ∈ convexHull ℝ (Lock.Plate.corners (q.rim i))) := by
  let f := b.sheet hu big sense rest
  intro q
  exact ⟨Decor.sides (q.base c) _ (fun i => (f i).bound),fun i => (f i).zero,fun i => (f i).core⟩

theorem packed (x : Word) (big : (40000:ℚ) ≤ L) (sense : Fin (supply x).n → Bool)
    (rest : ∀ i, Decor.powered x i = false →
      Outline (supply x).D (Lattice.Time.SourceTable.scale x) i) :
    let q := staged x big sense rest
    let b := q.base (Decor.unique_slots x)
    (∀ i : Decor.Face (supply x).D (supply x).height,
      (Decor.outline b L _ i).length ≤ 10) ∧
    (∀ i, 0 ∈ Lock.Plate.corners (q.rim i)) ∧
    (∀ i, ∀ z ∈ (supply x).D.corners i, q.old i z ∈ convexHull ℝ (Lock.Plate.corners (q.rim i))) :=
  (printed x).packed (pos x) big sense rest (Decor.printed x) (Printer.tree x)
    (Decor.unique_slots x) (Decor.select x) (fun w => (Decor.selected x w).1) (supply x).height

end VertexDecision.Universal.Fabric


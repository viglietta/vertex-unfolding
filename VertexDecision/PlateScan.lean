import VertexDecision.TemplateCatalog
import VertexDecision.PinScan

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Cap Tilt Lock Lock.Plate VertexDecision.Array
open scoped Classical

def Library.socketFor (d : Descriptor) (s : ℝ) (x : V2) :=
  if h : ∃ i : Socket, d.occupied i = true ∧ d.atFlag s i.flag = x
  then some h.choose else none

def Library.facing (d : Descriptor) (s : ℝ) (x : Option V2) :=
  Library.axis d s (x.bind (Library.socketFor d s))

variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U]
    (G : Skeleton U K) {s k : ℝ}

def Skeleton.tiltAt (s : ℝ) (root : G.Panels) (atPin : G.Panels → V2) : G.Panels → V2
  | .inl y => Library.facing (G.kind y) s
      (if Sum.inl y = root then none else some (atPin (.inl y)))
  | .inr _ => tagAxis s

def Skeleton.punched (h : Tiny s) (root : G.Panels) (entry : G.Panels → (G.kit h).Flag) :=
  (G.kit h).place fun z => Lens.applyTo (G.tiltAt s root (fun z => (entry z).2.val) z)

theorem Skeleton.punched_ok (h : Tiny s) (q : ScalarQ s) (p : G.Proper)
    (a : ∀ u, (G.kind u).exact) (m : ∀ u, G.kind u ∈ Library.kinds k)
    (P : (G.kit h).pins.Ancestry) {u : U} (r : P.root = .inl u) :
    let c := G.punched h P.root P.entry
    (G.kit h).Scaled (real2 ∘ c) ∧ Pins.Prototype P c (sizeAt G.kind s) ∧
      ∀ x, c x ∈ Library.points k s := by
  let A := G.kit h
  let w := sizeAt G.kind s
  let b := limitAt G.kind s
  let v := G.tiltAt s P.root (fun z => (P.entry z).2.val)
  have axes (z : G.Panels) :
      Lens.Fits (A.list z) (A.scale z) (w z) (b z) (v z) ∧
      (z ≠ P.root → Leads (v z) (P.entry z).2.val (Lock.Plate.corners (A.list z))) ∧
      ∀ x ∈ Lock.Plate.corners (A.list z), Lens.applyTo (v z) x ∈ Library.points k s := by
    rcases z with y|t
    · simp only [v,tiltAt,Library.facing]
      by_cases e : Sum.inl y = P.root
      · rw [ite_eq_left e]
        have f := Library.axis_spec h q (G.valid y) none (fun _ g => by cases g)
        exact ⟨f.1,fun ne => (ne e).elim,fun _ l => Library.position (m y) none l⟩
      have mem := G.main_entry h P r y e
      rw [ite_eq_right e,Option.bind_some,Library.socketFor,dite_eq_left mem]
      have ok := mem.choose_spec
      have f := Library.axis_spec h q (G.valid y) (some mem.choose) (by rintro j g; cases g; exact ok.1)
      have t := f.2 mem.choose rfl
      rw [ok.2] at t
      exact ⟨f.1,fun _ => t,fun _ l => Library.position (m y) (some mem.choose) l⟩
    · refine ⟨tag_fits h q,fun _ => ?_,fun x l => ?_⟩
      · rw [(G.tag_entry h P r t).1]
        exact tag_leads h
      · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr l,rfl⟩))
  let F := fun z => Lens.applyTo (v z)
  have exactAt : ∀ z, ∀ x ∈ Lock.Plate.corners (A.list z), rational2 x := sheet_exact q a
  have lead : A.Ahead P F := by
    intro z ne x l d
    have e : (P.entry z).1 = z := P.host z
    have g := (P.entry z).2.property
    have base : (P.entry z).2.val ∈ Lock.Plate.corners (A.list z) :=
      Eq.mp (congrArg (fun i => (P.entry z).2.val ∈ Lock.Plate.corners (A.list i)) e) g
    unfold F Lens.applyTo
    rw [Lens.convert (Lens.exact_lens (axes z).1.1 (exactAt z _ base)),
        Lens.convert (Lens.exact_lens (axes z).1.1 (exactAt z x l))]
    exact (axes z).2.1 ne x l d
  have ready := A.prototype w b P F (G.budgets h p) lead (fun z => (axes z).1.fit (exactAt z))
  exact ⟨ready.1,ready.2,fun x => (axes x.1).2.2 _ x.2.property⟩

end VertexDecision.Trace.Build

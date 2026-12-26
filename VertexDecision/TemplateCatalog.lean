import VertexDecision.UniformSpace
import VertexDecision.TemplateTree
import VertexDecision.FreeChoice

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Cap Tilt Lock Lock.Plate VertexDecision.Array
open scoped Classical

namespace Library

local instance lab : Fintype Label :=
  Fintype.ofList [.plain,.exposed,.single,.double] (by intro i; cases i <;> simp)
local instance test : Fintype Test :=
  Fintype.ofList [.zero,.slant,.low,.high,.lower,.upper] (by intro i; cases i <;> simp)
local instance rods : Fintype RodKind :=
  Fintype.ofList [.compare,.hinge,.bar] (by intro i; cases i <;> simp)
local instance sock : Fintype Socket :=
  Fintype.ofList [.tip,.tail,.face .top,.face .bottom,.face .left,.face .right]
    (by rintro (i|_|_) <;> try cases i
        all_goals simp)

abbrev Idx := (Label × Label × Label × Label) ⊕
  (Test × Bool × (Σ r : RodKind, Σ l : Bool, Branch r l))

def kind (k : ℝ) : Idx → Descriptor
  | .inl (a,b,c,d) => .tile a b c d
  | .inr (t,l,⟨_,_,i⟩) => Branch.desc (t.rise k) t.skew l i

def kinds (k : ℝ) := Finset.univ.image (kind k)

theorem covers {m n : ℕ} (Q : Fin m → Equation (Fin n)) (k : ℝ) (u : Main Q) :
    describe Q k u ∈ kinds k := by
  apply Finset.mem_image.mpr
  rcases u with g|⟨p,i⟩
  · exact ⟨.inl (_,_,_,_),Finset.mem_univ _,rfl⟩
  · exact ⟨.inr (p.dev.test,p.dev.long,⟨_,_,i⟩),Finset.mem_univ _,rfl⟩

def admissible (d : Descriptor) (s : ℝ) (socket : Option Socket) (v : V2) :=
  d.fits s v ∧ ∀ w, socket = some w → Leads v (d.atFlag s w.flag) (d.cornerSet s)

def axis (d : Descriptor) (s : ℝ) (w : Option Socket) :=
  if e : ∃ v, admissible d s w v then e.choose else (0:V2)

theorem axis_spec {d : Descriptor} {s : ℝ} (h : Tiny s) (q : ScalarQ s)
    (ok : d.admissible) (w : Option Socket) (active : ∀ i, w=some i → d.occupied i = true) :
    admissible d s w (axis d s w) := by
  have e : ∃ v, admissible d s w v := by
    cases w with
    | none =>
      obtain ⟨v,b⟩ := Descriptor.unrooted h q ok
      exact ⟨v,b,fun _ l => by cases l⟩
    | some i =>
      obtain ⟨v,b,t⟩ := Descriptor.atSocket h q ok i (active i rfl)
      exact ⟨v,b,fun j e => by cases e; exact t⟩
  rw [axis,dite_eq_left e]
  exact e.choose_spec

def points (k s : ℝ) : Finset P2 :=
  ((kinds k).biUnion (fun d => (Finset.univ : Finset (Option Socket)).biUnion (fun w =>
    (d.outlineAt s).toFinset.image (Lens.applyTo (axis d s w))))) ∪
      (tagList s).toFinset.image (Lens.applyTo (tagAxis s))

theorem position {k s : ℝ} {d : Descriptor} (m : d ∈ kinds k)
    (w : Option Socket) {x : V2} (h : x ∈ d.cornerSet s) :
    Lens.applyTo (axis d s w) x ∈ points k s :=
  Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨d,m,
    Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,List.mem_toFinset.mpr h,rfl⟩⟩⟩))

def widths (s : ℝ) : Finset ℝ := {6/5,linkSize s,plankSize,1/8,tagSize s}

theorem width_exact {s : ℝ} (q : ScalarQ s) (x : ℝ) (h : x ∈ widths s) : ScalarQ x := by
  simp only [widths,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  all_goals try simp only [linkSize,plankSize,thin,tagSize]
  all_goals scalar_closure

theorem width_inside {U : Type} (D : U → Descriptor) (s : ℝ) (u : U ⊕ Tags D) :
    sizeAt D s u ∈ widths s := by
  rcases u with v|t
  · change (D v).widthAt s ∈ widths s
    cases D v <;> simp [Descriptor.widthAt,widths]
  · change tagSize s ∈ widths s
    simp [widths]

end Library

variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U]
    (G : Skeleton U K) {s k : ℝ}

theorem Skeleton.finite_layout (h : Tiny s) (q : ScalarQ s) (p : G.Proper)
    (a : ∀ u, (G.kind u).exact) (m : ∀ u, G.kind u ∈ Library.kinds k) :
    ∃ (P : (G.kit h).pins.Ancestry) (c : (G.kit h).Flag → P2),
      (G.kit h).Scaled (real2 ∘ c) ∧ Pins.Prototype P c (sizeAt G.kind s) ∧
      ∀ x, c x ∈ Library.points k s := by
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨P,r⟩ := G.root_main h u
  let A := G.kit h
  let w := sizeAt G.kind s
  let b := limitAt G.kind s
  have axes (z : G.Panels) : ∃ v,
      Lens.Fits (A.list z) (A.scale z) (w z) (b z) v ∧
      (z ≠ P.root → Leads v (P.entry z).2.val (Lock.Plate.corners (A.list z))) ∧
      ∀ x ∈ Lock.Plate.corners (A.list z), Lens.applyTo v x ∈ Library.points k s := by
    rcases z with y|t
    · by_cases e : Sum.inl y = P.root
      · have f := Library.axis_spec h q (G.valid y) none (fun _ g => by cases g)
        exact ⟨_,f.1,fun ne => (ne e).elim,fun _ l => Library.position (m y) none l⟩
      obtain ⟨i,ok,d⟩ := G.main_entry h P r y e
      have f := Library.axis_spec h q (G.valid y) (some i) (by rintro j g; cases g; exact ok)
      have t := f.2 i rfl
      rw [d] at t
      exact ⟨_,f.1,fun _ => t,fun _ l => Library.position (m y) (some i) l⟩
    · refine ⟨_,tag_fits h q,fun _ => ?_,fun x l => ?_⟩
      · rw [(G.tag_entry h P r t).1]
        exact tag_leads h
      · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr l,rfl⟩))
  choose v f t j using axes
  let F := fun z => Lens.applyTo (v z)
  have exactAt : ∀ z, ∀ x ∈ Lock.Plate.corners (A.list z), rational2 x := sheet_exact q a
  have lead : A.Ahead P F := by
    intro z ne x l d
    have e : (P.entry z).1 = z := P.host z
    have g := (P.entry z).2.property
    have base : (P.entry z).2.val ∈ Lock.Plate.corners (A.list z) :=
      Eq.mp (congrArg (fun i => (P.entry z).2.val ∈ Lock.Plate.corners (A.list i)) e) g
    unfold F Lens.applyTo
    rw [Lens.convert (Lens.exact_lens (f z).1 (exactAt z _ base)),
        Lens.convert (Lens.exact_lens (f z).1 (exactAt z x l))]
    exact t z ne x l d
  have ready := A.prototype w b P F (G.budgets h p) lead (fun z => (f z).fit (exactAt z))
  exact ⟨P,A.place F,ready.1,ready.2,fun x => j _ _ x.2.property⟩

end VertexDecision.Trace.Build

import VertexDecision.DiskSurface
import VertexDecision.WallShared
import VertexDecision.DiskCyclesSocket

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Relation
open scoped Classical

private theorem transport_links {A F G : Type} {inc : F → A → Prop} {adj : A → A → Prop}
    (e : F ≃ G) (links : ∀ x a b, linkNodes inc adj x a → linkNodes inc adj x b →
      ReflTransGen (linkEdges inc adj x) a b)
    (x : A) (a b : G ⊕ A)
    (u : linkNodes (inc ∘ e.symm) adj x a)
    (v : linkNodes (inc ∘ e.symm) adj x b) :
    ReflTransGen (linkEdges (inc ∘ e.symm) adj x) a b := by
  let φ : F ⊕ A → G ⊕ A := Sum.map e id
  let ψ : G ⊕ A → F ⊕ A := Sum.map e.symm id
  have inv (a : G ⊕ A) : φ (ψ a) = a := by cases a <;> simp [φ,ψ]
  have back (a : G ⊕ A) (p : linkNodes (inc ∘ e.symm) adj x a) :
      linkNodes inc adj x (ψ a) := by cases a <;> exact p
  have lift (p q : F ⊕ A) (h : linkEdges inc adj x p q) :
      linkEdges (inc ∘ e.symm) adj x (φ p) (φ q) := by
    cases p <;> cases q <;> simp [φ,linkEdges] at h ⊢ <;> exact h
  have path := ReflTransGen.lift φ lift _ _ (links x _ _ (back a u) (back b v))
  unfold Function.onFun at path
  rwa [inv,inv] at path

private theorem active_of_reach {A F : Type} {inc : F → A → Prop} {adj : A → A → Prop}
    (closed : ∀ x y, adj x y → ExactlyTwo (fun f => inc f x ∧ inc f y))
    (reach : ∀ x y, ReflTransGen adj x y) (a b : A) (ne : a ≠ b) (x : A) :
    ∃ f, inc f x := by
  have other : ∃ y, y ≠ x := by
    by_cases eq : a = x
    · exact ⟨b,eq ▸ Ne.symm ne⟩
    · exact ⟨a,eq⟩
  obtain ⟨y,n⟩ := other
  cases reach y x with
  | refl => exact (n rfl).elim
  | tail _ e =>
    obtain ⟨f,_,_,k⟩ := closed _ _ e
    exact ⟨f,((k f).mpr (.inl rfl)).2⟩

variable {V T P B U : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool} {chart : Chart P sel}
variable [Fintype P] [Fintype T]
variable {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
variable {p : SurfaceV V P B sel → V3}

variable [Fintype (SurfaceV V P B sel)] [Fintype (IndexF U P sel)]
local notation "Use" => L.shellUses special sel order chart C count
local notation "Adj" => L.shellEdge special sel order chart C count

theorem Installed.sphere (h : L.Installed special sel order C count chart p)
    (allLow : Function.Surjective (L.base ∘ L.wall)) (allFloor : Function.Surjective C.floor)
    (occupied : ∀ f, ∃ x, Use f x)
    (twoSides : ∀ x f, Use f x → ExactlyTwo (fun y => Adj x y ∧ Use f y))
    (boundary : ∀ f x y, Use f x → Use f y →
      ReflTransGen (fun a b => Adj a b ∧ Use f a ∧ Use f b) x y)
    (euler : 2 * (Fintype.card (SurfaceV V P B sel) + Fintype.card (IndexF U P sel)) =
      Fintype.card {z : SurfaceV V P B sel × SurfaceV V P B sel // Adj z.1 z.2} + 4) :
    PolyhedralSphere (L.shellFace special sel order chart C count p) p Use Adj := by
  let gates : Fin 4 → SurfaceV V P B sel := fun k =>
    .inl (.inr (along (first special),some ⟨k.val,by omega⟩))
  have inj : Function.Injective gates := by
    intro i j e
    exact Fin.ext (congrArg (@Fin.val 28) (Option.some.inj (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj e))).2))
  have size := Fintype.card_le_of_injective gates inj
  have reach := L.connected special sel order chart C count allLow allFloor
  obtain ⟨simple,both,_,links⟩ := L.full_surface special sel order chart C count
  have shared : Clean Use Adj := by
    intro f g a b ne ab u v w z
    exact L.full_shared special sel order chart C count _ _ a b
      ((shellEquiv special sel).symm.injective.ne ne) ab u v w z
  have inc : Topology.Incidence Use Adj :=
    ⟨simple,both,twoSides,boundary,fun f g a b ne ab u v w z => (shared f g a b ne ab u v w z).1,
      L.shell_closed special sel order chart C count,transport_links (shellEquiv special sel) links⟩
  exact ⟨h.distinct,rfl,h.planar,occupied,active_of_reach inc.closed reach _ _
      (inj.ne (show (0 : Fin 4) ≠ 1 by decide)),inc.simple,inc.both,inc.twoSides,inc.boundary,
    h.convex,h.proper,shared,h.nonflat,inc.closed,inc.links,reach,euler,
    by simpa using size,inc.threeConnected reach⟩

theorem Installed.from_core (h : L.Installed special sel order C count chart p)
    (allLow : Function.Surjective (L.base ∘ L.wall)) (allFloor : Function.Surjective C.floor)
    (cycles : ∀ f, Circuit (L.coreUses special sel order C count f) (L.coreEdge special sel order C count))
    (euler : 2 * (Fintype.card (SurfaceV V P B sel) + Fintype.card (IndexF U P sel)) =
      Fintype.card {z : SurfaceV V P B sel × SurfaceV V P B sel // Adj z.1 z.2} + 4) :
    PolyhedralSphere (L.shellFace special sel order chart C count p) p Use Adj := by
  have c := L.shell_circuit special sel order chart C count cycles
  exact h.sphere allLow allFloor (fun f => (c f).occupied)
    (fun x f => (c f).two x) (fun f => (c f).boundary) euler

end VertexDecision.Cap.Outline

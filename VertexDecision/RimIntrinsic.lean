import VertexDecision.RimLinks

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare DiskMap DiskSection Links Relation Rim
open scoped Classical

variable {V T P B U E : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool}
variable [Fintype P] [Fintype T]
variable {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
variable {pos : CoreV V P B sel → V3}
variable {b : Batch (UnitDisk P sel)} {s : SurfaceE P sel}
variable {H : Links (UnitDisk P sel) (SurfaceE P sel)}
variable [Fintype (SurfaceV V P B sel)] [Fintype (IndexF U P sel)]
variable {M q t δ : ℝ} {K : Subfield ℝ} {rank : UnitDisk P sel → ℝ}

local notation "Use" => L.shellUses special sel order b.sort C count
local notation "Adj" => L.shellEdge special sel order b.sort C count
local notation "Node" => SurfaceV V P B sel
local notation "Core" => L.coreFace special sel order C count pos
local notation "World" => L.shellFace special sel order b.sort C count (install sel pos b)
local notation "RimPos" => rimPos sel pos
local notation "Sphere" => PolyhedralSphere World (install sel pos b) Use Adj

def RimSafe (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (C : Walls.Base L.perm B U)
    (count : Fintype.card T + 2 = Fintype.card (Option P))
    (b : Batch (UnitDisk P sel)) {H : Links (UnitDisk P sel) (SurfaceE P sel)}
    (s : SurfaceE P sel) (a : Seats H) :=
  ∀ d k, NoncrossingAt (L.shellUses special sel order b.sort C count)
    (L.shellEdge special sel order b.sort C count)
    (original sel (socket sel d k)) (a.pair s b d k)

theorem rim_safe (sphere : Sphere) (valid : b.Valid M q Core RimPos rank)
    (a : Seats H) (support : a.supports Core RimPos s M)
    (first : Core Shell.firstWall (a.point RimPos (s,false)))
    (last : Core (Shell.filler s) (a.point RimPos (s,true)))
    (ρ : Seats.Reading U (SurfaceE P sel) (UnitDisk P sel))
    (tour : ∀ d k, ∃ t : L.RimLink special sel order C count b d k,
        ∀ f, ρ d k f = t.rank (.inl f))
    (non : a.Nonalternating s b ρ) : L.RimSafe special sel order C count b s a := by
  intro d k f g p w fg pw fp fw gp gw
  obtain ⟨t,eq⟩ := tour d k
  let x : Node := original sel (socket sel d k)
  have start : linkNodes Use Adj x (t.f 0) := by
    rw [t.start _ (by decide)]
    exact L.seated special sel order C count b d k 0
  have reach (i : IndexF U P sel) (h : b.faces Core i (RimPos d k)) :
      ReflTransGen (linkEdges Use Adj x) (t.f 0) (.inl i) := by
    apply sphere.links _ _ _ start
    rw [← install_faces valid] at h
    obtain ⟨y,hy,e⟩ := h
    have same : y = x := sphere.distinct (e.trans (install_old sel pos b (socket sel d k)).symm)
    subst y
    exact hy
  obtain ⟨f0,g0⟩ := Seats.pair_on valid support first last fg
  obtain ⟨p0,w0⟩ := Seats.pair_on valid support first last pw
  have n := non _ _ _ _ _ _ fg pw
  rw [eq,eq,eq,eq] at n
  exact t.bypass (reach f f0) (reach g g0) (reach p p0) (reach w w0)
    (fun e => fp (Sum.inl.inj e)) (fun e => fw (Sum.inl.inj e))
    (fun e => gp (Sum.inl.inj e)) (fun e => gw (Sum.inl.inj e)) n

theorem choose_safe (sphere : Sphere) (valid : b.Valid M q Core RimPos rank)
    (a : Seats H) (support : a.supports Core RimPos s M)
    (first : Core Shell.firstWall (a.point RimPos (s,false)))
    (last : Core (Shell.filler s) (a.point RimPos (s,true))) :
    ∃ priority : End (SurfaceE P sel) → ℕ,
      L.RimSafe special sel order C count b s (a.reversePlan priority) := by
  obtain ⟨ρ,cut,tour⟩ := L.rim_readings special sel order C count b sphere
  let priority := a.priority s ρ
  have nested : (a.reversePlan priority).Nested ((a.reversePlan priority).priority s ρ) :=
    a.reverse_nested priority
  exact ⟨priority,rim_safe sphere valid _ support first last ρ tour
    (Seats.no_alternation cut nested)⟩

variable {slotEnd : Bool → P → Fin 3} {which : Ordinary P sel → Row → Bool → Bool}
variable {G : Links T (Nonroot r)}
local notation "Graph" => L.structureGraph special G sel order
local notation "Cut" => splitEdge special sel
local notation "Pins" => L.pin special sel order pos slotEnd which
local notation "addr" => L.assigned special slotEnd sel order which

theorem Parameters.intrinsic_rim [Fintype U]
    (p : L.Parameters special sel order C count pos slotEnd which G M q t δ K rank)
    (valid : b.Valid M q Core RimPos rank) (sphere : Sphere) :
    ∃ a : Seats Graph,
      (∀ u : End (SurfaceE P sel), (a.atRim u,(Graph).port u) = addr u.1 u.2) ∧
      a.point RimPos = Pins ∧ a.supports Core RimPos Cut M ∧
      L.RimSafe special sel order C count b Cut a := by
  obtain ⟨a,_,loc,eq,_⟩ := L.allocate_nested special sel order slotEnd which G p.hits (fun _ => 0)
  have support : a.supports Core RimPos Cut M := by
    unfold Seats.supports
    rw [eq]
    exact p.supports
  have first : Core Shell.firstWall (a.point RimPos (Cut,false)) := by
    rw [eq]
    exact L.first_entry special sel order C count pos slotEnd which (p.ends false)
  have last : Core (Shell.filler Cut) (a.point RimPos (Cut,true)) := by
    rw [eq]
    exact L.last_entry special sel order C count pos slotEnd which (p.ends true)
  obtain ⟨rank',safe⟩ := choose_safe sphere valid a support first last
  exact ⟨a.reversePlan rank',loc,eq _,support,safe⟩

end VertexDecision.Cap.Outline

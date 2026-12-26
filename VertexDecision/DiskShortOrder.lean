import VertexDecision.DiskShortStrictShared
import VertexDecision.DiskShortShell
import VertexDecision.FrameSingle
import VertexDecision.VariantScale

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare Variants FrameRecover
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 420000

variable {V T P B U : Type} {r : T}
    {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
    {order : Ordinary P sel → Bool} {chart : Chart P sel}
    [Fintype P] [Fintype T]
    {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
    {g : UnitDisk P sel → Fin 3}

local notation "U26" => L.shortUses special sel order chart C count g
local notation "Face" => ShortF U P sel
local notation "Vert" => ShortV V P B sel

def ShortOutsidePair {X Y : Type} (i k : X ⊕ Y) := (∃ f, i = .inl f) ∨ ∃ f, k = .inl f

def ShortCoreTests (u : (CoreF U P sel ⊕ UnitDisk P sel × ShortBand.Panel) → ShortV V P B sel → Prop)
    (d : Frame (ShortF U P sel) (ShortV V P B sel)) (z : ShortF U P sel → ShortV V P B sel → V2) :=
  ∀ (x : CoreV V P B sel) (i j k l : Face), let v : Vert := .inl x
    d.around v i < d.around v j → d.around v j < d.around v k → d.around v k < d.around v l →
    FrameInvariant.Single u v i k → FrameInvariant.Single u v j l →
    ShortOutsidePair i k → ShortOutsidePair j l →
    contacts u z v i k → contacts u z v j l → contacts u z v i j

def ShortFollows (tree : StrictTree.Tree (ShortF U P sel)) :=
  ∀ d, ∃ o, ∀ i j, tree.adj (.inr (d,i)) (.inr (d,j)) → (ShortBand.Profile.Path.tree o).adj i j

variable {z : ShortF U P sel → ShortV V P B sel → V2}
    {t : StrictTree.Tree (ShortF U P sel)}

theorem short_outside_of_single (exact : StrictTree.Exact U26 z t) (paths : ShortFollows t)
    {i k : Face} {v : Vert} (ne : i ≠ k)
    (s : FrameInvariant.Single U26 v i k) (h : contacts U26 z v i k) :
    ShortOutsidePair i k ∧ ∃ x, v = .inl x := by
  rcases i with i|⟨d,i⟩
  · refine ⟨.inl ⟨_,rfl⟩,?_⟩
    cases v
    · exact ⟨_,rfl⟩
    exact False.elim h.1
  rcases k with k|⟨e,k⟩
  · refine ⟨.inr ⟨_,rfl⟩,?_⟩
    cases v
    · exact ⟨_,rfl⟩
    exact False.elim h.2.1
  have adj : t.adj (.inr (d,i)) (.inr (e,k)) := by
    by_contra sep
    have left : z (.inr (d,i)) v ∈ convexHull ℝ (StrictTree.corners U26 z (.inr (d,i))) :=
      subset_convexHull ℝ _ ⟨v,h.1,rfl⟩
    exact Set.disjoint_left.mp ((exact _ _ ne).2 sep) left
      (subset_convexHull ℝ _ ⟨v,h.2.1,h.2.2.symm⟩)
  obtain ⟨p,_,rfl⟩ := h.1
  obtain ⟨q,_,u⟩ := h.2.1
  obtain ⟨rfl,rfl⟩ := shortPoint_inj sel chart u
  obtain ⟨o,m⟩ := paths e
  obtain ⟨w,diff,a,b⟩ := ShortBand.Profile.Path.adjacent_shared (g e) (m i k adj) q
  have eq := s (shortPoint sel chart e w) ⟨w,a,rfl⟩ ⟨w,b,rfl⟩
  exact (diff (shortPoint_inj sel chart eq).2).elim

theorem short_disk_order [Fintype U] [Fintype B] [Fintype V]
    {d : Frame Face Vert} {a : Vert → Vert → Prop} {D : Direction U26 a}
    {s : Face → V3 → Prop} {p : Vert → V3}
    (sphere : PolyhedralSphere s p U26 a) (faith : Faithful D d)
    (exact : StrictTree.Exact U26 z t) (paths : ShortFollows t) :
    OnSurface d (contacts U26 z) ↔ ShortCoreTests U26 d z := by
  constructor
  · exact fun law x i j k l f q y _ _ _ _ => law (.inl x) i j k l f q y
  intro rule
  apply (FrameInvariant.surface_iff_single sphere faith
    (j:=contacts U26 z) (fun _ _ _ h => ⟨h.1,h.2.1⟩)).mpr
  intro v i j k l f q y r w h e
  have ik : i ≠ k := fun a => (f.trans q).ne (congrArg (d.around v) a)
  have jl : j ≠ l := fun a => (q.trans y).ne (congrArg (d.around v) a)
  obtain ⟨left,x,rfl⟩ := short_outside_of_single exact paths ik r h
  exact rule x i j k l f q y r w left (short_outside_of_single exact paths jl w e).1 h e

end VertexDecision.Cap.Outline

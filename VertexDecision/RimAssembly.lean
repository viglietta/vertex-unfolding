import VertexDecision.RimAttach
import VertexDecision.TenTheorem

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare Variants FrameRecover SectorOrder
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

def Covered {X Y D : Type} (r : X → ℕ) (s : Y → ℕ) (pool : D → Type)
    (labels : ∀ d, pool d → Fin 3) (left : ∀ d, pool d → ℕ) (right : D → Trim.Index → ℕ)
    (slots : ∀ d, pool d → Trim.Index) (link : X → Y → Prop) :=
  (∃ t, ∀ i k, link i k → r i = t ∨ s k = t) ∨
    ∃ d v, ∀ i k, link i k → ∃ e, labels d e = v ∧
      EitherWay (left d e) (right d (slots d e)) (r i) (s k)

theorem Covered.no_alternating {X Y D : Type} {r : X → ℕ} {s : Y → ℕ} {pool : D → Type}
    {labels : ∀ d, pool d → Fin 3} {left : ∀ d, pool d → ℕ} {right : D → Trim.Index → ℕ}
    {slots : ∀ d, pool d → Trim.Index} {link : X → Y → Prop}
    (h : Covered r s pool labels left right slots link)
    (ok : ∀ d, ClearPairs (labels d) (left d) (right d ∘ slots d))
    {i j : X} {k l : Y} (a : r i < r j) (b : r j < s k) (c : s k < s l)
    (one : link i k) (two : link j l) : False := by
  rcases h with ⟨t,u⟩|⟨d,v,u⟩
  · rcases u _ _ one with h|h <;> rcases u _ _ two with g|g <;> omega
  obtain ⟨e,m,w⟩ := u _ _ one
  obtain ⟨f,n,z⟩ := u _ _ two
  exact ok d e f (m.trans n.symm) _ _ _ _ a b c w z

variable {V T P B U : Type} {r : T}
    {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
    {order : Ordinary P sel → Bool} {chart : Chart P sel}
    [Fintype P] [Fintype T]
    {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
    {g : UnitDisk P sel → Fin 3}

local notation "U26" => L.trimUses special sel order chart C count g
local notation "Face" => TrimF U P sel
local notation "Vert" => TrimV V P B sel


def RimContact (u : TrimF U P sel → TrimV V P B sel → Prop)
    (z : TrimF U P sel → TrimV V P B sel → V2) (x : CoreV V P B sel) (i j : Face) :=
  i ≠ j ∧ FrameInvariant.Single u (.inl x) i j ∧ OutsidePair i j ∧ contacts u z (.inl x) i j

theorem assemble_rim [Fintype U] [Fintype B] [Fintype V]
    {D : Type} {pool : D → Type} {labels : ∀ d, pool d → Fin 3}
    {left : ∀ d, pool d → ℕ} {right : D → Trim.Index → ℕ} {slots : ∀ d, pool d → Trim.Index}
    {z : Face → Vert → V2} {t : StrictTree.Tree Face}
    {d : Frame Face Vert} {a : Vert → Vert → Prop} {ori : Direction U26 a}
    {s : Face → V3 → Prop} {p : Vert → V3}
    (sphere : PolyhedralSphere s p U26 a) (faith : Faithful ori d)
    (m : StrictTree.Metric p U26 z) (up : Up d z)
    (exact : StrictTree.Exact U26 z t) (paths : Follows t)
    (ok : ∀ i, ClearPairs (labels i) (left i) (right i ∘ slots i))
    (holds : ∀ x, Covered (d.around (.inl x)) (d.around (.inl x))
      pool labels left right slots (RimContact U26 z x)) :
    JointLayout p U26 a := by
  refine ⟨ori,d,faith,z,t,m,exact,up,(disk_order sphere faith exact paths).mpr ?_⟩
  intro x i j k l v a b c r s f q e h
  have ik : i ≠ k := fun g => (a.trans b).ne (congrArg (d.around v) g)
  have jl : j ≠ l := fun g => (b.trans c).ne (congrArg (d.around v) g)
  exact ((holds x).no_alternating ok a b c ⟨ik,r,f,e⟩ ⟨jl,s,q,h⟩).elim

end VertexDecision.Cap.Outline

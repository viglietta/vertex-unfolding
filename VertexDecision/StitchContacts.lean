import VertexDecision.Stitches
import VertexDecision.RimIntrinsic
import VertexDecision.CoreLinkOrder

noncomputable section
namespace VertexDecision.DiskSection.Stitches
open Flare Cap Cap.Links DiskMap Branches Relation
open scoped Classical
set_option maxHeartbeats 400000

variable {U D E : Type} {G : Links D E} {walls : Shell.Core U E → V3 → Prop}
  {s : E} {b : Batch D} {r : Seats G} {rim : D → Fin 3 → V3}
  {d : Development (initial walls s)} {v : Development (b.faces walls)}
  {M q : ℝ} {rank : D → ℝ}
local notation "F" => Shell.All U E D Panel

structure Sound (b : Batch D) (r : Seats G) (rim : D → Fin 3 → V3)
    (d : Development (initial walls s)) (v : Development (b.faces walls)) (M q : ℝ)
    (rank : D → ℝ) : Prop where
  valid : b.Valid M q walls rim rank
  exterior : ∀ z k f g, r.pair s b z k f g →
    b.faces walls f (rim z k) ∧ b.faces walls g (rim z k)
  kept : Retains r s b walls rim d v

variable (h : Sound b r rim d v M q rank)
  {f g : Shell.All U E D Panel} {p : V3}

theorem ends (b : Batch D) (walls : Shell.Core U E → V3 → Prop) (z : D) (i : Index)
    (p : V3) (e : p = b.low z i ∨ p = b.high z i) :
    b.faces walls (.inr (z,side i)) p ∧ b.faces walls (.inr (z,cap i)) p := by
  rcases e with rfl|rfl
  · exact ⟨.inr (.inr (.inl rfl)),.inl rfl⟩
  exact ⟨.inr (.inr (.inr rfl)),.inr (.inl rfl)⟩

theorem start_eq (s : E) (i : Start U) : (Sum.inl (base s i) : F) = startFace s i := by
  rcases i with _|(_|_) <;> rfl

include h in
theorem Sound.correct (a : Joint b r rim d p f g) :
    b.faces walls f p ∧ b.faces walls g p ∧ v.place f p = v.place g p := by
  cases a with
  | old i j x m n e =>
    rw [start_eq,start_eq]
    exact ⟨by rwa [startFace_eq],by rwa [startFace_eq],h.kept.old i j _ m n e⟩
  | port z k f g e =>
    exact ⟨(h.exterior z k f g e).1,(h.exterior z k f g e).2,h.kept.pairs z k f g e⟩
  | edge z i p e =>
    have u := ends b walls z i p e
    refine ⟨u.1,u.2,?_⟩
    rcases e with rfl|rfl
    · exact (h.kept.edges z i).1
    exact (h.kept.edges z i).2
  | crown z i => exact ⟨.inr (.inr rfl),.inr (.inr rfl),h.kept.tips z i 0⟩

def Shared (b : Batch D) (walls : Shell.Core U E → V3 → Prop) (p : V3) (f g : F) :=
  ∃ y, y ≠ p ∧ b.faces walls f y ∧ b.faces walls g y

inductive Single (b : Batch D) (r : Seats G) (rim : D → Fin 3 → V3) (s : E) :
    V3 → F → F → Prop
  | old (i j : Shell.Core U E) (x : V3) : Single b r rim s x (.inl i) (.inl j)
  | pair (z k f g) (e : r.pair s b z k f g) : Single b r rim s (rim z k) f g
  | tip (z : D) (i : Index) : Single b r rim s (b.W z) (.inr (z,cap i)) (.inr (z,cap 0))

include h in
theorem Sound.single (a : Joint b r rim d p f g) (n : ¬Shared b walls p f g) :
    Single b r rim s p f g := by
  cases a with
  | old i j x => exact .old _ _ _
  | port z k f g e => exact .pair z k f g e
  | crown z i => exact .tip z i
  | edge z i p e =>
    have ne : b.high z i ≠ b.low z i := by
      intro u
      have k := (h.valid.geometry z).distinct (a₁:=band (next i)) (a₂:=band i) u
      exact next_ne i (Option.some.inj (Sum.inr.inj k))
    rcases e with rfl|rfl
    · exact (n ⟨_,ne,ends b walls z i _ (.inr rfl)⟩).elim
    exact (n ⟨_,ne.symm,ends b walls z i _ (.inl rfl)⟩).elim

end VertexDecision.DiskSection.Stitches

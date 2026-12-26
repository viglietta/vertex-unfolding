import VertexDecision.StitchContacts
import VertexDecision.AdjacentBypass

noncomputable section
namespace VertexDecision.DiskSection.Stitches
open Flare Cap Cap.Links DiskMap Branches LinkGuard Relation Rim
open scoped Classical
set_option maxHeartbeats 400000

variable {U D E : Type} {G : Links D E} {walls : Shell.Core U E → V3 → Prop}
  {s : E} {b : Batch D} {r : Seats G} {rim : D → Fin 3 → V3}
  {d : Development (initial walls s)} {v : Development (b.faces walls)}
  {M q : ℝ} {rank : D → ℝ}
  {f g a c : Shell.All U E D Panel} {p : V3}
local notation "F" => Shell.All U E D Panel

def Isolated (v : Development (b.faces walls)) :=
  ∀ (p : V3) (x y : Shell.Core U E) (a c : F), PairAt v p (.inl x) (.inl y) →
    PairAt v p a c → Sum.inl x ≠ a → Sum.inl x ≠ c → Sum.inl y ≠ a → Sum.inl y ≠ c → False

def Chosen (b : Batch D) (r : Seats G) (rim : D → Fin 3 → V3)
    (d : Development (initial walls s)) (p : V3) (f g : F) :=
  f ≠ g ∧ Joint b r rim d p f g

variable (h : Sound b r rim d v M q rank)
include h

theorem Sound.hit (j : Chosen b r rim d p f g) : PairAt v p f g :=
  ⟨j.1,h.correct j.2⟩

theorem Sound.split (iso : Isolated v) (i : Chosen b r rim d p f g)
    (j : Chosen b r rim d p a c) (e : ¬ Shared b walls p f g)
    (fa : f ≠ a) (fc : f ≠ c) (ga : g ≠ a) (gc : g ≠ c) :
    (∃ z k, p = rim z k ∧ r.pair s b z k f g) ∨
      (∃ z, p = b.W z ∧ g = .inr (z,cap 0)) := by
  cases h.single i.2 e with
  | old x y => exact (iso _ x y a c (h.hit i) (h.hit j) fa fc ga gc).elim
  | pair z k _ _ u => exact .inl ⟨z,k,rfl,u⟩
  | tip z _ => exact .inr ⟨z,rfl,rfl⟩

theorem Sound.rim_ne (z t : D) (k : Fin 3) : rim z k ≠ b.W t := by
  have e : b.pos z (DiskMap.base ((b.sort z).symm k)) = rim z k := by
    rw [h.valid.at_base,Equiv.apply_symm_apply]
  intro hit
  have eq : b.pos z (DiskMap.base ((b.sort z).symm k)) = b.pos t tip := e.trans hit
  obtain rfl := h.valid.equal_disk eq
  have := (h.valid.geometry z).distinct eq
  contradiction

theorem Sound.two (iso : Isolated v) (i : Chosen b r rim d p f g)
    (j : Chosen b r rim d p a c) (e : ¬ Shared b walls p f g) (l : ¬ Shared b walls p a c)
    (fa : f ≠ a) (fc : f ≠ c) (ga : g ≠ a) (gc : g ≠ c) :
    ∃ z k, p = rim z k ∧ r.pair s b z k f g ∧ r.pair s b z k a c := by
  have X := h.split iso i j e fa fc ga gc
  have Y := h.split iso j i l fa.symm ga.symm fc.symm gc.symm
  rcases X with ⟨z,k,u,t⟩|⟨z,u,t⟩ <;> rcases Y with ⟨y,m,w,o⟩|⟨y,w,o⟩
  · have eq : b.pos z (DiskMap.base ((b.sort z).symm k)) =
        b.pos y (DiskMap.base ((b.sort y).symm m)) := by
      rw [h.valid.at_base,h.valid.at_base,Equiv.apply_symm_apply,Equiv.apply_symm_apply,u.symm,w]
    obtain rfl := h.valid.equal_disk eq
    have km := (b.sort z).symm.injective (Sum.inl.inj ((h.valid.geometry z).distinct eq))
    subst m
    exact ⟨z,k,u,t,o⟩
  · exact (h.rim_ne z y k (u.symm.trans w)).elim
  · exact (h.rim_ne y z m (w.symm.trans u)).elim
  have eq : b.pos z tip = b.pos y tip := u.symm.trans w
  obtain rfl := h.valid.equal_disk eq
  exact (gc (t.trans o.symm)).elim

end VertexDecision.DiskSection.Stitches

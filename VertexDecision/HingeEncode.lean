import VertexDecision.HingeUpper
import VertexDecision.OpenArity

namespace VertexDecision.ETR.Hinge
open Flare Rim

def slots (f v : ℕ) := labels f v + v*(f*f)

theorem slots_count (f v : ℕ) : slots f v = varCount f v := by
  unfold slots varCount labels
  ring

def index (f v : ℕ) : Labels (Fin f) (Fin v) ≃ Fin (slots f v) :=
  (Equiv.sumCongr (number f v)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

variable {f v : ℕ}

def encoded (u : Indexed f v) (tab : Table (Fin f) (Fin v)) : Formula (Fin (slots f v)) :=
  (build (List.finRange f) u.row u.coord u.root tab).rename (index f v)

theorem encoded_iff (u : Indexed f v) (tab : Table (Fin f) (Fin v))
    {adj : Fin v → Fin v → Prop} (good : Faithful (uses u.row) adj tab)
    (inj : Function.Injective (spatial ∘ u.coord)) :
    (∃ w, (encoded u tab).eval w) ↔ Opens (spatial ∘ u.coord) (uses u.row) adj :=
  (Formula.rename_iff (index f v) _).trans
    (correct (List.finRange f) u.row u.coord u.root (by simp) good inj)

theorem encoded_size (u : Indexed f v) (tab : Table (Fin f) (Fin v)) {m l : ℕ}
    (c : CoordBound u.coord l) (arity : ∀ i, (u.row i).length ≤ m) :
    (encoded u tab).quadratic (2*l+4) ∧ (encoded u tab).size ≤ totalSize f m ∧
    RealSystem.Circuit.length (encoded u tab) ≤ slots f v + (2*l+6)*totalSize f m := by
  have q := degree (List.finRange f) u.row u.coord u.root tab c
  have z := size_build (List.finRange f) u.row u.coord u.root tab m arity
  rw [List.length_finRange] at z
  obtain ⟨a,b⟩ := (build (List.finRange f) u.row u.coord u.root tab).preserve (index f v) (2*l+4)
  have q' : (encoded u tab).quadratic (2*l+4) := b.mpr q
  have z' : (encoded u tab).size ≤ totalSize f m := a.trans_le z
  refine ⟨q',z',?_⟩
  rw [RealSystem.Circuit.length,Fintype.card_fin]
  exact Nat.add_le_add_left ((mass_size q').trans (Nat.mul_le_mul_left _ z')) _

theorem slots_mono {i j : ℕ} (a : f ≤ i) (b : v ≤ j) : slots f v ≤ slots i j := by
  unfold slots labels
  gcongr

theorem totalSize_mono {i j : ℕ} (a : f ≤ i) (b : v ≤ j) : totalSize f v ≤ totalSize i j := by
  unfold totalSize budget rootedSize checksSize
  gcongr

end VertexDecision.ETR.Hinge

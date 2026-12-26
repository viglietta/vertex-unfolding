import VertexDecision.DiskShortStrictTile

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare StrictTree DiskStrict Branches

variable {c : Profile} {t : ℝ} {W : V3} {o i : Index} {z : V2}

namespace Path

abbrev Slot := Fin 11 × Fin 4

def no (u : Slot) := 4*u.1.val + u.2.val

def selected (j : Index) : Fin 4 → ShortBand.Panel
  | 0 => side j
  | 1 => cap j
  | 2 => cap (next j)
  | _ => side (next j)

def firstPin (j : Index) : Fin 4 → Pt
  | 0 => band j
  | 1 => band (next j)
  | 2 => tip
  | _ => band (next j)

def lastPin (j : Index) : Fin 4 → Pt
  | 0 => band (next j)
  | 1 => tip
  | 2 => band (next j)
  | _ => band (next (next j))

def firstPos (s : Piece) : Fin 4 → V2
  | 0 => s.a
  | 1 => s.p
  | 2 => s.w
  | _ => s.q

def lastPos (s : Piece) : Fin 4 → V2
  | 0 => s.p
  | 1 => s.w
  | 2 => s.q
  | _ => s.c

def closed (s : Piece) : Fin 4 → Set V2
  | 0 => s.S
  | 1 => s.firstCap
  | 2 => s.lastCap
  | _ => s.T

def order (o : Index) (u : Slot) := selected (beginAt o u.1.val) u.2

private def split (u : Slot) : Bool × Fin 11 × Bool :=
  (decide (u.2=1 ∨ u.2=2),u.1,decide (2 ≤ u.2.val))

theorem order_bij (o : Index) : Function.Bijective (order o) := by
  have e (u : Slot) : order o u = ((split u).1,label o (split u).2) := by
    rcases u with ⟨i,k⟩
    rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with
      rfl|rfl|rfl|rfl <;> rfl
  have inj : Function.Injective (order o) := by
    intro i j h
    rw [e,e] at h
    have a := Prod.mk.inj h
    have one : ∀ i j, split i = split j → i = j := by decide
    exact one i j (Prod.ext a.1 ((labels o).1 a.2))
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp [Slot,ShortBand.Panel,Index]⟩

def serial (o : Index) := (Equiv.ofBijective (order o) (order_bij o)).symm

theorem serial_order (o : Index) (u : Slot) : serial o (order o u) = u :=
  (serial o).apply_symm_apply u

theorem order_serial (o : Index) (f : ShortBand.Panel) : order o (serial o f) = f :=
  (serial o).symm_apply_apply f

def predSlot (u : Slot) : Slot :=
  if u.2 = 0 then (u.1-1,3) else (u.1,u.2-1)

theorem prev : ∀ i, i ≠ ((0,0) : Slot) → no (predSlot i) + 1 = no i := by decide

def tree (o : Index) : StrictTree.Tree ShortBand.Panel where
  root := order o (0,0)
  parent f := order o (predSlot (serial o f))
  rank f := (no (serial o f) : ℝ)
  down f ne := by
    have diff : serial o f ≠ (0,0) := fun e => ne ((order_serial o f).symm.trans (congrArg _ e))
    rw [serial_order]
    exact Nat.cast_lt.mpr (Nat.lt_of_succ_le (prev _ diff).le)

theorem tree_adj (o : Index) (u v : Slot) :
    (tree o).adj (order o u) (order o v) ↔ no u + 1 = no v ∨ no v + 1 = no u := by
  simp only [StrictTree.Tree.adj,tree,Ne,serial_order,(order_bij o).1.eq_iff]
  have one : ∀ a b, no a = no b → a = b := by decide
  have lo : ∀ a, no a + 1 ≠ no (0,0) := by decide
  constructor
  · rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact .inr (prev _ p)
    exact .inl (prev _ p)
  rintro (e|e)
  · have p : v ≠ (0,0) := fun h => lo u (e.trans (congrArg _ h))
    exact .inr ⟨p,one _ _ (Nat.add_right_cancel ((prev _ p).trans e.symm))⟩
  have p : u ≠ (0,0) := fun h => lo v (e.trans (congrArg _ h))
  exact .inl ⟨p,one _ _ (Nat.add_right_cancel ((prev _ p).trans e.symm))⟩

theorem tile_exists {s : Piece} (r : Realizes c t W i s) (k : Fin 4) :
    ∃ D, c.Tile t W (selected i k) (firstPin i k) (lastPin i k)
      (firstPos s k) (lastPos s k) (closed s k) D := by
  rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with
    rfl|rfl|rfl|rfl
  · obtain ⟨g,p,l,h,e⟩ := r.1
    exact lateral_tile p l h e
  · exact (cap_tiles r).1
  · exact (cap_tiles r).2
  obtain ⟨g,p,l,h,e⟩ := r.2.1
  exact lateral_tile p l h e

end Path
end VertexDecision.DiskSection.ShortBand.Profile

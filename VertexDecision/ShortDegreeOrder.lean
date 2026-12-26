import VertexDecision.ShortDegreeStrip

noncomputable section
namespace VertexDecision.Cap.Blocks
open scoped Classical

variable {Z F V W : Type} (D : Blocks Z F V W)

def Cycles := ∀ a b, D.block a = D.block b → Cyclic D.next a b

def atRank (f : F) (i : ℕ) := D.next^[i] (D.seed f)

theorem atRank_zero (f : F) : D.atRank f 0 = D.seed f := rfl

theorem atRank_succ (f : F) (i : ℕ) : D.atRank f (i+1) = D.next (D.atRank f i) :=
  Function.iterate_succ_apply' _ _ _

@[simp] theorem atRank_block (f : F) (i : ℕ) : D.block (D.atRank f i) = f := by
  induction i with
  | zero => exact D.inside f
  | succ i ih => rw [atRank_succ,D.same,ih]

namespace Cycles
variable {D} (C : D.Cycles)
include C

theorem hit (z : Z) : ∃ i, D.atRank (D.block z) i = z := by
  have h := C (D.seed (D.block z)) z (D.inside _)
  generalize D.block z = f at *
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail _ e ih =>
    obtain ⟨i,h⟩ := ih
    exact ⟨i+1,by rw [atRank_succ,h]; exact e⟩

def rank (z : Z) := Nat.find (C.hit z)

theorem arrive (z : Z) : D.atRank (D.block z) (C.rank z) = z := Nat.find_spec (C.hit z)

theorem minimal {z : Z} {i : ℕ} (h : D.atRank (D.block z) i = z) : C.rank z ≤ i :=
  Nat.find_min' (C.hit z) h

theorem unique {z w : Z} (h : D.block z = D.block w) (e : C.rank z = C.rank w) : z=w := by
  have a := C.arrive z
  rw [h,e,C.arrive] at a
  exact a.symm

theorem zero_iff (z : Z) : C.rank z = 0 ↔ z = D.hub z := by
  constructor
  · intro e
    have a := C.arrive z
    rw [e] at a
    exact a.symm
  · intro e
    exact Nat.eq_zero_of_le_zero (C.minimal (i:=0) e.symm)

theorem increment (z : Z) (h : D.next z ≠ D.hub z) : C.rank (D.next z) = C.rank z + 1 := by
  have a := C.minimal (z:=D.next z) (i:=C.rank z+1) (by rw [D.same,atRank_succ,C.arrive])
  have b := C.arrive (D.next z)
  rw [D.same] at b
  cases t : C.rank (D.next z) with
  | zero => exact (h ((C.zero_iff _).mp t |>.trans (D.hub_next _))).elim
  | succ i =>
    rw [t,atRank_succ] at b
    have := C.minimal (D.next.injective b)
    omega

def size (f : F) := C.rank (D.next.symm (D.seed f)) + 1

theorem close (z : Z) : C.rank z+1 = C.size (D.block z) ↔ D.next z = D.hub z := by
  unfold size
  constructor
  · intro e
    have g : z = D.next.symm (D.seed (D.block z)) :=
      C.unique (by rw [D.before,D.inside]) (Nat.succ.inj e)
    exact D.next.eq_symm_apply.mp g
  · intro e
    exact congrArg (fun z => C.rank z+1) (D.next.eq_symm_apply.mpr e)

theorem before (z : Z) : C.rank z < C.size (D.block z) := by
  have h := C (D.seed (D.block z)) z (D.inside _)
  suffices ∀ y, Cyclic D.next (D.seed (D.block z)) y → C.rank y < C.size (D.block y) from this z h
  intro y p
  induction p with
  | refl =>
    rw [(C.zero_iff _).mpr (D.hub_seed _).symm]
    exact Nat.succ_pos _
  | @tail a b _ e ih =>
    subst b
    by_cases g : D.next a = D.hub a
    · rw [(C.zero_iff _).mpr (g.trans (D.hub_next _).symm)]
      exact Nat.succ_pos _
    · have u := mt (C.close a).mp g
      rw [D.same,C.increment a g]
      omega

theorem index {f : F} {i : ℕ} (h : i < C.size f) : C.rank (D.atRank f i) = i := by
  induction i with
  | zero => exact (C.zero_iff _).mpr (D.hub_seed _).symm
  | succ i ih =>
    have eq := ih (by omega)
    have ne : D.next (D.atRank f i) ≠ D.hub (D.atRank f i) := by
      intro e
      have k := (C.close _).mpr e
      rw [atRank_block,eq] at k
      omega
    rw [atRank_succ,C.increment _ ne,eq]

theorem enough (f : F) : 3 ≤ C.size f := by
  have a := C.increment (D.seed f) (by rw [D.hub_seed]; exact D.no_loop _)
  have b := C.increment (D.next (D.seed f)) (by rw [D.hub_next,D.hub_seed]; exact D.long _)
  have h := C.before (D.next (D.next (D.seed f)))
  rw [D.same,D.same,D.inside,b,a] at h
  omega

theorem next_rank (z : Z) : Short.follows (C.size (D.block z)) (C.rank z) (C.rank (D.next z)) := by
  by_cases e : D.next z = D.hub z
  · exact .inr ⟨(C.close z).mpr e,(C.zero_iff _).mpr (e.trans (D.hub_next _).symm)⟩
  · exact .inl (C.increment _ e).symm

theorem live_rank (z : Z) :
    D.Live z ↔ 0 < C.rank z ∧ C.rank z+1 < C.size (D.block z) := by
  unfold Live Ne
  rw [← C.zero_iff,← C.close]
  have := C.before z
  omega

def num (t : D.Chip) := C.rank t.val - 1
def area (t : D.Chip) := C.size (D.block t.val)

theorem good (t : D.Chip) : C.num t + 2 < C.area t := by
  have := (C.live_rank t.val).mp t.property
  unfold area num
  omega

theorem chip_unique {t u : D.Chip} (b : D.block t.val = D.block u.val) (h : C.num t = C.num u) :
    t = u := by
  have a := (C.live_rank t.val).mp t.property
  have d := (C.live_rank u.val).mp u.property
  unfold num at h
  exact Subtype.ext (C.unique b (by omega))

theorem chip {f : F} {k : ℕ} (h : k+2 < C.size f) :
    ∃ t : D.Chip, D.block t.val = f ∧ C.num t = k := by
  have i := C.index (f:=f) (i:=k+1) (by omega)
  have live : D.Live (D.atRank f (k+1)) := by
    rw [C.live_rank,atRank_block,i]
    omega
  exact ⟨⟨_,live⟩,D.atRank_block _ _,by simp [num,i]⟩

end Cycles
end VertexDecision.Cap.Blocks

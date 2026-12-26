import VertexDecision.Listing
import VertexDecision.TrialResult
import VertexDecision.ExecutableOutline

namespace VertexDecision.Scan
open Cap Cap.Outline

namespace Listing
variable {U T V B P C : Type} {j : T}

def asOption (p : Listing P) : Listing (Option P) :=
  ⟨none :: p.data.map some,by rintro (_|x) <;> simp [p.all]⟩

def disks (t : Listing T) (p : Listing P) (c : Listing C) : Listing (Disk T P C) :=
  (((t.sum p).sum p).sum (c.sum (c.sum c))).sum (c.sum c)

variable {sel : Nonroot j → Fin 3}

def vertices (v : Listing V) (b : Listing B) (d : Listing (UnitDisk P sel)) :
    Listing (CoreV V P B sel) := (v.sum ((fin 3).prod d)).sum b

def faces (u : Listing U) (e : Listing (SurfaceE P sel)) :
    Listing (CoreF U P sel) := u.sum e.asOption

theorem all_unique [DecidableEq C] (l : Listing C) : ∀ x, x ∈ l.unique :=
  fun x => List.mem_dedup.mpr (l.all x)

end Listing

variable {U K R : Type} [DecidableEq R] (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es)

def bottom (x : R) : A.Bottom :=
  match h : es.find? (fun i => decide (A.pin (.inr i) = x)) with
  | some i => ⟨A.pin (.inl i),fun ⟨k,e⟩ => by cases A.pin.injective e⟩
  | none => ⟨x,fun ⟨k,e⟩ => List.find?_eq_none.mp h k (all k) (decide_eq_true e)⟩

theorem bottom_eq (x : R) : bottom A es all x = A.point x := by
  unfold bottom
  split
  · rename_i i e
    have h : A.pin (.inr i) = x := by simpa using List.find?_some e
    rw [← h,← A.joint]
    exact (A.keep_point ⟨A.pin (.inl i),fun ⟨_,e⟩ => by cases A.pin.injective e⟩).symm
  · exact (A.keep_point _).symm

def successor (w : Option A.WallIndex) :=
  unlabel A (advance A es (label A w))

variable [Fintype R]

include all in
theorem successor_eq (w : Option A.WallIndex) : successor A es w = A.plan.succ w := by
  rw [successor,advance_eq A es all,A.ordered]
  have e : label A w = A.plates.mark w := rfl
  apply A.plates.mark.injective
  rw [e,A.plates.marked]
  generalize A.plates.march (A.plates.mark w) = x
  unfold unlabel
  split
  · rename_i h; exact h.symm
  · rfl

omit [Fintype R] in
def ground (w : Option A.WallIndex) :=
  let v := label A w
  bottom A es all (if v.2 = 0 then v.1 else A.along v.1)

omit [Fintype R] in
theorem ground_eq (w : Option A.WallIndex) : ground A es all w = A.plates.ground (A.plates.mark w) := by
  dsimp only [ground]
  rw [bottom_eq]
  change A.point _ = (if (label A w).2 = 0 then A.point _ else A.point _)
  split <;> rfl

end VertexDecision.Scan

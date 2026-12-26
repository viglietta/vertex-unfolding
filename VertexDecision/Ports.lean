import VertexDecision.Bays

namespace VertexDecision.Trace

inductive Slot
  | across (i j : ℕ)
  | rise (i j : ℕ)
  | link (i j : ℕ)
  | diagonal (i j : ℕ)
  | lower (i j : ℕ)
  | upper (i j : ℕ)
  deriving DecidableEq

namespace Slot

def bay : Slot → Bay
  | .across i j => .lateral i (4*j)
  | .rise i j => .low i j
  | .link i j => .high i j
  | .diagonal i j => .lateral i (4*j+2)
  | .lower i j => .lateral i (4*j+1)
  | .upper i j => .lateral (i+1) (4*j+3)

def left : Slot → Node
  | .across i j | .rise i j | .diagonal i j | .lower i j => .main i j
  | .link i j | .upper i j => .aux i j

def right : Slot → Node
  | .across i j => .main (i+1) j
  | .rise 0 j => .main 0 (j+1)
  | .rise (i+1) j | .lower i j => .aux i j
  | .link i j | .diagonal i j => .main (i+1) (j+1)
  | .upper i j => .main (i+2) (j+1)

def dir (u : ℤ) : Slot → Pt
  | .rise _ _ | .link _ _ => (0,4*u)
  | _ => (4*u,0)

def entry (u : ℤ) (s : Slot) := s.bay.center u - s.dir u
def exitPt (u : ℤ) (s : Slot) := s.bay.center u + s.dir u

theorem distinct : Function.Injective bay := by
  intro a b h
  cases a <;> cases b <;> simp [bay] at h ⊢ <;> omega

theorem different (s : Slot) : s.left ≠ s.right := by
  cases s <;> simp [left,right]
  rename_i i j
  cases i <;> simp

theorem separated {u : ℤ} (up : 0 < u) {a b : Slot}
    (h : near (8*u) (a.bay.center u) (b.bay.center u)) : a = b :=
  distinct (reserved up _ _ h)

theorem ports {u : ℤ} (up : 0 < u) (s : Slot) :
    s.left.foot u (s.entry u) ∧ s.right.foot u (s.exitPt u) := by
  have aux (s : Slot) (h : ∀ i j, s ≠ .rise i j) :
      s.left.foot u (s.entry u) ∧ s.right.foot u (s.exitPt u) := by
    cases s with
    | rise i j => exact (h i j rfl).elim
    | _ =>
      simp only [left,right,entry,exitPt,bay,Bay.center,Bay.addr,dir,
        Node.foot,Node.Y,Node.col,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
        regular,middle,wing,branch]
      push_cast
      ring_nf
      simp_all only [true_and,and_true,true_or,or_true]
      omega
  by_cases e : ∃ i j, s = .rise i j
  · obtain ⟨i,j,rfl⟩ := e
    cases i <;>
      simp [left,right,entry,exitPt,bay,Bay.center,Bay.addr,dir,Node.foot,Node.Y,Node.col,
        regular,middle,wing,branch] <;> ring_nf <;> simp <;> omega
  · exact aux s (by simpa using e)

end Slot
end VertexDecision.Trace

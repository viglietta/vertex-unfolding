import VertexDecision.BlockFans
import VertexDecision.LowTriangles

noncomputable section
namespace VertexDecision.Cap.Blocks
open Flare Plane Cell Slice

variable {Z F V W : Type} (A : Blocks Z F V W) (Y : V → V2)

def Touch (i j : F) := ∃ z w, A.block z = i ∧ A.block w = j ∧
  A.start z = A.start (A.next w) ∧ A.start w = A.start (A.next z)

def Away (i j : F) := ∃ n : V2, ∃ c : ℝ,
  (∀ z, A.block z = i → 0 < dot2 n (A.Located Y z) - c) ∧
  (∀ z, A.block z = j → dot2 n (A.Located Y z) - c < 0)

def CleanPlan := A.Positive Y ∧ ∀ i j, i ≠ j → A.Touch i j ∨ A.Away Y i j

variable {A Y} {i j : F}

theorem Touch.symm (h : A.Touch i j) : A.Touch j i := by
  obtain ⟨z,w,t,u,l,r⟩ := h
  exact ⟨w,z,u,t,r,l⟩

theorem Away.symm (h : A.Away Y i j) : A.Away Y j i := by
  obtain ⟨n,c,l,r⟩ := h
  have opposite (x : V2) : dot2 (-n) x - -c = -(dot2 n x - c) := by simp [dot2]; ring
  exact ⟨-n,-c,fun z t => by rw [opposite]; exact neg_pos.mpr (r z t),
    fun z t => by rw [opposite]; exact neg_lt_zero.mpr (l z t)⟩

theorem Away.cut (h : A.Away Y i j) :
    Cuts Y (A.sheet i) (A.sheet j) ∧ Few (A.sheet i ∩ A.sheet j) := by
  obtain ⟨n,c,l,r⟩ := h
  constructor
  · refine ⟨_,linear n c,?_,?_⟩
    · rintro _ ⟨z,t,rfl⟩
      exact ⟨(l _ t).le,fun k => ((l _ t).ne' k).elim⟩
    · rintro _ ⟨z,t,rfl⟩
      exact ⟨(r _ t).le,fun k => ((r _ t).ne k).elim⟩
  · rintro _ ⟨⟨z,t,rfl⟩,⟨w,u,e⟩⟩
    have p := r _ u
    unfold Located at p
    rw [e] at p
    exact (lt_asymm p (l _ t)).elim

theorem Touch.cut (h : A.Touch i j) (p : A.Positive Y) :
    Cuts Y (A.sheet i) (A.sheet j) ∧ Few (A.sheet i ∩ A.sheet j) := by
  obtain ⟨a,b,rfl,rfl,x,y⟩ := h
  let f := Cell.turn (Y (A.start a)) (Y (A.start (A.next a)))
  have l (z : V) (hz : z ∈ A.sheet (A.block a)) :
      0 ≤ f (Y z) ∧ (f (Y z)=0 → z=A.start a ∨ z=A.start b) := by
    obtain ⟨u,t,rfl⟩ := hz
    have q := p.weak t.symm
    exact ⟨q.1,fun e => (q.2 e).imp (congrArg A.start) (fun g => (congrArg A.start g).trans y.symm)⟩
  have r (z : V) (hz : z ∈ A.sheet (A.block b)) :
      f (Y z) ≤ 0 ∧ (f (Y z)=0 → z=A.start a ∨ z=A.start b) := by
    obtain ⟨u,t,rfl⟩ := hz
    have q := p.weak t.symm
    have e : f (Y (A.start u)) = -Cell.turn (A.Located Y b)
        (A.Located Y (A.next b)) (A.Located Y u) := by
      unfold Located f
      rw [← y,← x]
      simp [Cell.turn,det]
      ring
    rw [e]
    exact ⟨neg_nonpos.mpr q.1,fun t => (q.2 (neg_eq_zero.mp t)).symm.imp
      (fun g => (congrArg A.start g).trans x.symm) (congrArg A.start)⟩
  constructor
  · refine ⟨f,through _ _,fun z h => ⟨(l z h).1,?_⟩,fun z h => ⟨(r z h).1,?_⟩⟩
    · intro e
      rcases (l _ h).2 e with rfl|rfl
      · exact ⟨_,A.same _,x.symm⟩
      · exact ⟨_,rfl,rfl⟩
    · intro e
      rcases (r _ h).2 e with rfl|rfl
      · exact ⟨_,rfl,rfl⟩
      · exact ⟨_,A.same _,y.symm⟩
  · have k (z) (h : z ∈ A.sheet (A.block a) ∩ A.sheet (A.block b)) :=
      (l _ h.1).2 (le_antisymm (r _ h.2).1 (l _ h.1).1)
    intro u hu v hv w hw
    rcases k _ hu with rfl|rfl <;> rcases k _ hv with rfl|rfl <;> rcases k _ hw with rfl|rfl <;> simp

theorem CleanPlan.triangles (h : A.CleanPlan Y) (p q : A.Chip) :
    Meet Y (A.triangle p) (A.triangle q) := by
  by_cases eq : A.block p.val = A.block q.val
  · exact h.1.same_fan p q eq
  obtain ⟨a,b⟩ := (h.2 _ _ eq).elim (fun e => e.cut h.1) (fun e => e.cut)
  exact a.restrict b (h.1.injective _) (inside_sheet p) (inside_sheet q)

end VertexDecision.Cap.Blocks

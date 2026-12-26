import VertexDecision.TopVertices

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Patch Separation Slice
open Flare.Sections (Form)
open scoped Classical

variable {V T P : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool} {v : Corner V T P → V3} {R : Cladding P sel}
variable {low : V → V2} {u : Side T → V2} {mouth : Bool → P → Bool → V2}
variable {N : Bool × P → V2} {d : ℝ}

theorem Overlay.within (g : L.Overlay special low u mouth N d v)
    {S : Set V2} (cv : Convex ℝ S)
    (base : ∀ i, xy (v (.inl i)) ∈ S) (slots : ∀ b p (i : Bool), xy (v (Cap.S b p (if i then 2 else 0))) ∈ S)
    (x : Corner V T P) : xy (v x) ∈ S := by
  have a : ∀ j, squeeze d (placeAt low u mouth N j) ∈ S → xy (v j) ∈ S := by
    intro j k
    change flatPlan v j ∈ S
    rw [g.projection]
    exact k
  have b (i) : squeeze d (low i) ∈ S := by
    have z := base i
    change flatPlan v (.inl i) ∈ S at z
    rw [g.projection] at z
    exact z
  have c (m p i) : squeeze d (mouth m p i) ∈ S := by
    have z := slots m p i
    change flatPlan v _ ∈ S at z
    rw [g.projection] at z
    cases i <;> simpa [Cap.S,placeAt,highAt_slot,slotPlan] using z
  have fan (x y z w : V2) (f : Cell.Fan x y z w)
      (p : squeeze d y ∈ S) (q : squeeze d z ∈ S) (t : squeeze d w ∈ S) : squeeze d x ∈ S := by
    have k := interior_subset f.interior
    have e : squeeze d x ∈ convexHull ℝ ((squeeze d ∘ id) '' ({y,z,w} : Set V2)) := by
      exact squeeze_hull d (Y := id) (by simpa using k)
    apply convexHull_min _ cv e
    rintro _ ⟨i,m,rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
    rcases m with rfl|rfl|rfl
    · exact p
    · exact q
    · exact t
  have hub (s) : squeeze d (u s) ∈ S :=
    fan _ _ _ _ (Cell.Balanced.inner (g.court.ring.inner s)) (b _) (b _) (b _)
  have all (m p i) : squeeze d (slotPlan mouth N m p i) ∈ S := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact c m p false
    · exact fan _ _ _ _ (g.streets.notch m p) (c _ _ _) (c _ _ _) (hub _)
    · exact c m p true
  apply a
  rcases x with i|⟨j,(t|p)|p⟩
  · exact b i
  · exact hub (j,t)
  · exact all false p j
  · exact all true p j

structure Levels (v : Corner V T P → V3) (R : Cladding P sel) (H Z : ℝ) : Prop where
  low : ∀ i, (v (.inl i)).2.2 = H
  high : ∀ j, H < (v (.inr j)).2.2
  cap : ∀ j, (v j).2.2 ≤ Z
  apex : ∀ c, Z < (R.frame c).D.2.2
  bound : ∀ c, (R.frame c).D.2.2 < H+1
  thin : Z < H+1

variable {H Z : ℝ}

namespace Decked
variable (g : L.Decked special sel order v R)
include g

theorem within (o : L.Overlay special low u mouth N d v)
    {S : Set V2} (cv : Convex ℝ S)
    (base : ∀ i, xy (v (.inl i)) ∈ S) (slots : ∀ b p (i : Bool), xy (v (Cap.S b p (if i then 2 else 0))) ∈ S)
    (x : Vertex V P sel) : xy (topPos v R x) ∈ S := by
  have k := o.within cv base slots
  rcases source_cases sel x with ⟨a,rfl⟩|⟨c,m,i,rfl⟩
  · rw [on_corner]
    exact k a
  exact convexHull_min (by rintro _ ⟨j,_,rfl⟩; exact k j) cv (g.mark_inside c m i)

variable (z : Levels v R H Z)
include z

theorem above_base (x : Vertex V P sel) :
    H ≤ (topPos v R x).2.2 ∧ ((topPos v R x).2.2 = H → ∃ i, x = .inl i) := by
  have b (i) : H ≤ (v i).2.2 := by
    cases i
    · exact (z.low _).ge
    exact (z.high _).le
  rcases source_cases sel x with ⟨a,rfl⟩|⟨c,m,i,rfl⟩
  · rw [on_corner]
    refine ⟨b a,?_⟩
    rcases a with q|q
    · exact fun _ => ⟨q,rfl⟩
    exact fun h => ((z.high q).ne' h).elim
  let l : Form := ⟨0,0,1,-H⟩
  have test (p : V3) : l.atPt p = p.2.2 - H := by simp [l,Form.atPt,sub_eq_add_neg]
  have all : ∀ j ∈ marks (L.roof special c.val), 0 ≤ l.atPt (v j) := by
    intro j _; rw [test]; exact sub_nonneg.mpr (b j)
  have t : H ≤ Z := (b (L.roof special c.val).c).trans (z.cap _)
  have p := g.protect all (by rw [test]; exact sub_pos.mpr (t.trans_lt (z.apex c))) m i
  rw [test] at p
  exact ⟨(sub_pos.mp p).le,fun e => ((sub_pos.mp p).ne' e).elim⟩

theorem below_cap (x : Vertex V P sel) : (topPos v R x).2.2 < H+1 := by
  rcases source_cases sel x with ⟨a,rfl⟩|⟨c,m,i,rfl⟩
  · rw [on_corner]
    exact (z.cap a).trans_lt z.thin
  let l : Form := ⟨0,0,-1,H+1⟩
  have test (p : V3) : l.atPt p = H+1 - p.2.2 := by simp [l,Form.atPt]; ring
  have all : ∀ j ∈ marks (L.roof special c.val), 0 ≤ l.atPt (v j) := by
    intro j _; rw [test]; exact sub_nonneg.mpr ((z.cap j).trans z.thin.le)
  have p := g.protect all (by rw [test]; exact sub_pos.mpr (z.bound c)) m i
  rw [test] at p
  exact sub_pos.mp p

theorem touch_base (f : Piece P sel) {x : V3} (m : Hull (L.roofFace special sel order v R f) x) :
    H ≤ x.2.2 ∧ (x.2.2 = H → ∃ i, L.holds special sel order f (.inl i) ∧ v (.inl i) = x) := by
  have low (i) : topPos v R (Sum.inl i) = v (.inl i) := rfl
  induction m with
  | vertex h =>
    obtain ⟨u,p,rfl⟩ := h
    refine ⟨(g.above_base z u).1,fun e => ?_⟩
    obtain ⟨i,rfl⟩ := (g.above_base z u).2 e
    exact ⟨i,p,rfl⟩
  | @between x y t ht st _ _ a b =>
    have s := sub_pos.mpr st
    have p := mul_le_mul_of_nonneg_left a.1 s.le
    have q := mul_le_mul_of_nonneg_left b.1 ht.le
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    refine ⟨by linarith only [p,q],fun e => ?_⟩
    have ax : x.2.2 = H := le_antisymm (le_of_mul_le_mul_left (by linarith only [q,e]) s) a.1
    have by' : y.2.2 = H := le_antisymm (le_of_mul_le_mul_left (by linarith only [p,e]) ht) b.1
    obtain ⟨i,u,rfl⟩ := a.2 ax
    obtain ⟨j,w,rfl⟩ := b.2 by'
    have l := L.project special sel order (f := f) (x := .inl i) u
    have m := L.project special sel order (f := f) (x := .inl j) w
    have ij : i = j := by
      unfold uses Triangle.has at l m
      grind
    subst j
    exact ⟨i,u,by rw [sub_smul,one_smul,sub_add_cancel]⟩

end Decked
end VertexDecision.Cap.Outline

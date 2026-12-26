import VertexDecision.Width
import VertexDecision.Cap

noncomputable section
namespace VertexDecision
open Flare Relation Cap

variable {C D S E : Type} {face : Face C D S → V3 → Prop}
variable [Fintype C] [Fintype D] (P : Parts face)


section
variable {A : Type} {shape : A → V3 → Prop}

def joined (d : Development shape) := ReflTransGen d.layout.joint

theorem back {d : Development shape} {x y : A} (path : joined d x y) :
    joined d y x := by
  unfold joined at *
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (d.layout.reverse e)

def retainAll (d : Development shape) : Development shape :=
  {d with retained := d.layout.joint, contact := fun _ _ h => h}

end

variable (d : Development face)

def reachesDisk (x : C) (i : D) := ∃ s, d.layout.joint (.inl x) (.inr (i,s))

structure Attachments (P : Parts face) (d : Development face) (G : Links D E)
    (special : E) (filler : E → C) (tip : S) : Prop where
  plates : ∀ p, P.plate p → joined d (.inl P.root) (.inl p)
  left : d.layout.step P.root P.left
  right : d.layout.step P.root P.right
  first : reachesDisk d P.left (G.left special)
  last : reachesDisk d P.right (G.right special)
  pairs : ∀ e, e ≠ special → reachesDisk d (filler e) (G.left e) ∧
    reachesDisk d (filler e) (G.right e)
  all : ∀ c ∈ P.ordinary, ∃ e, e ≠ special ∧ filler e = c
  tips : ∀ i s, joined d (.inr (i,s)) (.inr (i,tip))

omit [Fintype C] in
theorem assemble {G : Links D E} {special : E} {filler : E → C} {tip : S}
    (a : Attachments P d G special filler tip) (conn : G.Connected) :
    (retainAll d).connected := by
  let root : Face C D S := .inl P.root
  let T (i : D) : Face C D S := .inr (i,tip)
  have port {c : C} {i : D} (u : reachesDisk d c i) : joined d (.inl c) (T i) := by
    obtain ⟨s,j⟩ := u
    exact (a.tips i s).head j
  have first : joined d root (T (G.left special)) := (port a.first).head a.left
  have last : joined d root (T (G.right special)) := (port a.last).head a.right
  have link (e : E) : joined d (T (G.left e)) (T (G.right e)) := by
    by_cases k : e = special
    · subst e; exact (back first).trans last
    · exact (back (port (a.pairs e k).1)).trans (port (a.pairs e k).2)
  have disk (i : D) : joined d root (T i) := by
    induction conn (G.left special) i with
    | refl => exact first
    | tail _ j ih =>
      rcases j with ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ih.trans (link e)
      · exact ih.trans (back (link e))
  have all (x : Face C D S) : joined d root x := by
    rcases x with c|⟨i,s⟩
    · by_cases m : c ∈ P.ordinary
      · obtain ⟨e,k,rfl⟩ := a.all c m
        exact (disk _).trans (back (port (a.pairs e k).1))
      by_cases l : c = P.left
      · subst c; exact .single a.left
      by_cases r : c = P.right
      · subst c; exact .single a.right
      exact a.plates c ⟨m,l,r⟩
    · exact (disk i).trans (back (a.tips i s))
  exact fun x y => (back (all x)).trans (all y)

end VertexDecision

import VertexDecision.Uniform
import VertexDecision.Cap

namespace VertexDecision.Array.Spine
open Relation Cap Flare Slide

abbrev Main (L : ℕ) := Fin (L+1) × Fin (L+1)
abbrev Gap (L : ℕ) := Fin L × Fin L
abbrev Link (L : ℕ) := Fin L ⊕ Fin L × Fin (L+1)
abbrev Body (L : ℕ) := Main L ⊕ Gap L
abbrev Hinge (L : ℕ) := Link L ⊕ Gap L

def base (L : ℕ) : Links (Main L) (Link L) where
  left := Sum.elim (fun j => (0,j.castSucc)) (fun t => (t.1.castSucc,t.2))
  right := Sum.elim (fun j => (0,j.succ)) (fun t => (t.1.succ,t.2))

def host {L : ℕ} (p : Gap L) : Main L := (p.1.succ,p.2.castSucc)
def graph (L : ℕ) : Links (Body L) (Hinge L) := (base L).attach host

theorem base_connected (L : ℕ) : (base L).Connected := by
  have vertical (j : Fin (L+1)) : ReflTransGen (base L).Adj (0,0) (0,j) := by
    induction j using Fin.induction with
    | zero => exact .refl
    | succ k ih => exact ih.tail ((base L).edge (.inl k))
  have reach (p : Main L) : ReflTransGen (base L).Adj (0,0) p := by
    obtain ⟨i,j⟩ := p
    induction i using Fin.induction with
    | zero => exact vertical j
    | succ k ih => exact ih.tail ((base L).edge (.inr (k,j)))
  exact fun u v => ((base L).reverse (reach u)).trans (reach v)

theorem counts (L : ℕ) :
    Fintype.card (Body L) = 2*L*(L+1)+1 ∧ Fintype.card (Hinge L) = 2*L*(L+1) := by
  simp only [Body,Hinge,Main,Link,Gap,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  constructor <;> ring

theorem tree (L : ℕ) : (graph L).Tree := by
  apply (graph L).tree ((base L).attach_connected host (base_connected L))
  rw [(counts L).1,(counts L).2]

variable {L : ℕ} (F W : Bodies) (s : ℝ)

def pose : Body L → Pose :=
  Sum.elim (fun p => F p.1.val p.2.val) (fun p => W p.1.val p.2.val)

def axis : Hinge L → V2 × V2
  | .inl (.inr _) => (E,N)
  | _ => (N,E)

def attached (a : Hinge L) : Prop :=
  tether s (axis a).1 (axis a).2
    (pose F W ((graph L).left a)) (pose F W ((graph L).right a))

theorem hinge_iff :
    (Parallel (F 0 0) ∧ ∀ a : Hinge L, attached F W s a) ↔
    Span s F L ∧ (∀ i < L, ∀ j < L, tether s N E (F (i+1) j) (W i j)) := by
  constructor
  · rintro ⟨h,g⟩
    exact ⟨⟨h,fun j e => g (.inl (.inl ⟨j,e⟩)),
      fun i a j b => g (.inl (.inr (⟨i,a⟩,⟨j,Nat.lt_succ_of_le b⟩)))⟩,
      fun i a j b => g (.inr (⟨i,a⟩,⟨j,b⟩))⟩
  · rintro ⟨⟨u,v,w⟩,k⟩
    refine ⟨u,?_⟩
    rintro ((j|⟨i,j⟩)|⟨i,j⟩)
    · exact v j.val j.isLt
    · exact w i.val i.isLt j.val (Nat.le_of_lt_succ j.isLt)
    · exact k i.val i.isLt j.val j.isLt

theorem all_attached {n m : ℕ} {Q : Fin m → Equation (Fin n)} {k : ℝ}
    (b : Board Q F W s k) : ∀ a : Hinge (n+3*m), attached F W s a :=
  ((hinge_iff F W s).mpr ⟨b.spine,fun i a j c => (b.cells i a j c).1⟩).2

end VertexDecision.Array.Spine

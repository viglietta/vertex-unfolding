import VertexDecision.Trace

namespace VertexDecision.Trace
open Relation

def step (a b : Pt) := |a.1-b.1|+|a.2-b.2|=1
def walk (S : Set Pt) := ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ step a b)

variable {S T : Set Pt} {a b c : Pt} {x y z : ℤ}

theorem walk.map (h : walk S a b) (f : Pt → Pt) (mem : ∀ p ∈ S, f p ∈ T)
    (edge : ∀ p q, step p q → step (f p) (f q)) : walk T (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨mem _ e.1,mem _ e.2.1,edge _ _ e.2.2⟩

theorem walk.reverse (h : walk S a b) : walk S b a := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    exact ih.head ⟨e.2.1,e.1,by
      simpa only [step,abs_sub_comm] using e.2.2⟩

theorem interval (S : Set Pt) (f : ℤ → Pt) (edges : ∀ t, step (f t) (f (t+1)))
    (xy : x ≤ y) (all : ∀ t, x ≤ t → t ≤ y → f t ∈ S) : walk S (f x) (f y) := by
  suffices ∀ k : ℕ, ∀ w : ℤ, x+k = w → w ≤ y → walk S (f x) (f w) from
    this (y-x).toNat y (by omega) le_rfl
  intro k
  induction k with
  | zero =>
    intro w e _
    rw [show w=x by omega]
    exact .refl
  | succ n ih =>
    intro w e h
    have a := ih (w-1) (by omega) (by omega)
    have b := edges (w-1)
    rw [sub_add_cancel] at b
    exact a.tail ⟨all _ (by omega) (by omega),all _ (by omega) h,b⟩

theorem interval_both (S : Set Pt) (f : ℤ → Pt) (edges : ∀ t, step (f t) (f (t+1)))
    (all : ∀ t, min x y ≤ t → t ≤ max x y → f t ∈ S) : walk S (f x) (f y) := by
  rcases le_total x y with h|h
  · exact interval S f edges h (by simpa [min_eq_left h,max_eq_right h] using all)
  · exact (interval S f edges h (by simpa [min_eq_right h,max_eq_left h] using all)).reverse

theorem row (S : Set Pt) (all : ∀ t, min x y ≤ t → t ≤ max x y → (t,z) ∈ S) :
    walk S (x,z) (y,z) :=
  interval_both S (fun t => (t,z)) (by intro t; simp [step]) all

theorem col (S : Set Pt) (all : ∀ t, min x y ≤ t → t ≤ max x y → (z,t) ∈ S) :
    walk S (z,x) (z,y) :=
  interval_both S (fun t => (z,t)) (by intro t; simp [step]) all

theorem turn_back (h : walk S (0,0) (-x,-y)) (symm : ∀ p ∈ S, -p ∈ S) :
    walk S (0,0) (x,y) := by
  have g := h.map (T := S) (fun p => -p) symm (by
    intro p q e
    simp only [step,Prod.fst_neg,Prod.snd_neg,neg_sub_neg,abs_sub_comm] at e ⊢
    exact e)
  simpa using g

def connected (S : Set Pt) (r : Pt) := r ∈ S ∧ ∀ p ∈ S, walk S r p

def shifted (S : Set Pt) (v : Pt) := {x | x-v ∈ S}

theorem connected.shift (h : connected S a) (v : Pt) : connected (shifted S v) (a+v) := by
  refine ⟨by simp [shifted,h.1],?_⟩
  intro p e
  have g := (h.2 (p-v) e).map (T := shifted S v) (·+v) (by simp [shifted])
    (by simp [step])
  rwa [sub_add_cancel] at g

theorem connected.tree (h : connected S a) (finite : S.Finite) :
    ∃ G : Cap.Links S (Cap.Nonroot (⟨a,h.1⟩ : S)), G.Tree ∧
    ∀ e, step (G.left e).val (G.right e).val := by
  let _ := finite.fintype
  let R (p q : S) := step p.val q.val
  apply Cap.spanning R ⟨a,h.1⟩
  rintro ⟨x,m⟩
  induction h.2 x m with
  | refl => exact .refl
  | tail _ edge ih => exact (ih edge.1).tail edge.2.2

end VertexDecision.Trace

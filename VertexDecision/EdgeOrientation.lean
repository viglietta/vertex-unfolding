import VertexDecision.Isometric
import VertexDecision.Scale

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Plane Separation DiskSection Branches
open scoped Classical

abbrev Arrow := Socket × Socket

def follows : List Arrow → Bool
  | [] => true
  | [_] => true
  | x::y::t => decide (x.2=y.1 ∧ x.1≠y.2) && follows (y::t)

theorem follows_all : ∀ m, follows (darts (cycle m)) = true := by decide

private theorem either {p q n : V2} (ne : p ≠ q) (h : dot2 n p = dot2 n q) :
    ∃ t : ℝ, n = t • Cell.right p q := by
  unfold dot2 at h
  by_cases a : q.2 = p.2
  · have b : p.1 ≠ q.1 := fun k => ne (Prod.ext k a.symm)
    have e : n.1 = 0 := by
      rw [a] at h
      exact (mul_eq_zero.mp (by linarith : n.1*(p.1-q.1)=0)).resolve_right (sub_ne_zero.mpr b)
    refine ⟨n.2/(p.1-q.1),?_⟩
    ext <;> simp [Cell.right,a,e,sub_ne_zero.mpr b]
  refine ⟨n.1/(q.2-p.2),?_⟩
  ext
  · simp [Cell.right, sub_ne_zero.mpr a]
  simp only [Prod.smul_snd,Cell.right,smul_eq_mul]
  have t := sub_ne_zero.mpr a
  field_simp
  linarith

def Swings (z : Socket → V2) (m : Row) (e : Arrow) (r : ℝ) :=
  ∀ k ∈ cycle m, k ≠ e.1 → k ≠ e.2 → 0 < r*Cell.turn (z e.1) (z e.2) (z k)

def AlongCycle (z : Socket → V2) (m : Row) (r : ℝ) :=
  ∀ e ∈ darts (cycle m), Swings z m e r

variable {v : Socket → V3} {g : V3 → V2} {m : Row}

theorem Certified.orients (b : Certified v) (u : Isometric (cells v m) g)
    (e : Arrow) (he : e ∈ darts (cycle m)) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ Swings (g ∘ v) m e r := by
  have s : step m e.1 e.2 := .inl he
  obtain ⟨ne,⟨p,q⟩,_⟩ := local_counts s
  obtain ⟨l,a,c,t⟩ := b.convex _ _ _ s
  obtain ⟨n,h,j⟩ := u.forms l
  have pos (k) (hk : k ∈ cycle m) : cells v m (v k) := ⟨k,hk,rfl⟩
  rw [j _ (pos _ p)] at a
  rw [j _ (pos _ q)] at c
  have diff : g (v e.1) ≠ g (v e.2) :=
    fun h => ne (b.distinct (u.inj (pos _ p) (pos _ q) h))
  obtain ⟨r,rfl⟩ := either diff (n := n) (by linarith only [a,c])
  have good : Swings (g ∘ v) m e r := by
    intro k hk u w
    have z := t k hk u w
    rw [j _ (pos _ hk)] at z
    simp only [Function.comp_apply,← Cell.right_score]
    simp only [dot2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at z a ⊢
    linarith only [z,a]
  rcases le_total 0 r with h|h
  · refine ⟨1,.inl rfl,?_⟩
    intro k hk u w
    rw [one_mul]
    exact pos_of_mul_pos_right (good k hk u w) h
  refine ⟨-1,.inr rfl,?_⟩
  intro k hk u w
  rw [neg_one_mul,neg_pos]
  exact neg_of_mul_pos_right (good k hk u w) h

private theorem orient_step {x y : Arrow} {s t : ℝ} {z : Socket → V2}
    (sx : s = 1 ∨ s = -1) (ty : t = 1 ∨ t = -1)
    (a : x ∈ darts (cycle m)) (b : y ∈ darts (cycle m)) (e : x.2 = y.1) (n : x.1 ≠ y.2)
    (f : Swings z m x s) (g : Swings z m y t) : s = t := by
  obtain ⟨u,j,_⟩ := local_counts (show step m x.1 x.2 from .inl a)
  obtain ⟨v,k,_⟩ := local_counts (show step m y.1 y.2 from .inl b)
  have h := f _ k.2 n.symm (by rw [e];exact v.symm)
  have l := g _ j.1 (by rw [← e];exact u) n
  rw [Cell.rotate,e] at h
  rcases sx with rfl|rfl <;> rcases ty with rfl|rfl <;> first | rfl | linarith only [h,l]

theorem Certified.oriented (b : Certified v) (u : Isometric (cells v m) g) :
    ∃ r, (r = 1 ∨ r = -1) ∧ AlongCycle (g ∘ v) m r := by
  have all (l : List Arrow) (mem : ∀ x ∈ l, x ∈ darts (cycle m)) (f : follows l) :
      ∃ r, (r = 1 ∨ r = -1) ∧ ∀ e ∈ l, Swings (g ∘ v) m e r := by
    induction l with
    | nil => exact ⟨1,.inl rfl,by simp⟩
    | cons x l ih =>
      have a := mem x (by simp)
      obtain ⟨r,s,p⟩ := b.orients u x a
      cases l with
      | nil => exact ⟨r,s,by simpa⟩
      | cons y t =>
        simp only [follows,Bool.and_eq_true,decide_eq_true_eq] at f
        obtain ⟨q,v,z⟩ := ih (fun _ w => mem _ (List.mem_cons_of_mem _ w)) f.2
        have e := orient_step s v a (mem y (by simp)) f.1.1 f.1.2 p (z y (by simp))
        subst q
        exact ⟨r,s,fun k h => (List.mem_cons.mp h).elim (fun d => d.symm ▸ p) (z k)⟩
  exact all _ (fun _ e => e) (follows_all m)

end VertexDecision.Cap.Patch

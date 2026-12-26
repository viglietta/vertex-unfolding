import VertexDecision.Segments
import VertexDecision.Compass
import VertexDecision.Strip
import VertexDecision.Splice

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare Relation
open scoped Classical

def Three (s : Set V2) := ∀ p q : V2, ∃ x ∈ s, x ≠ p ∧ x ≠ q

theorem wide_three {s : Set V2} {w : ℝ} (h : ExceedsWidth s w) (hw : 0 < w) : Three s := by
  intro p q
  have k : ∃ n : V2, sq2 n = 1 ∧ dot2 n (p-q) = 0 := by
    by_cases a : p = q
    · exact ⟨E,by norm_num [E,sq2,dot2],by simp [a,dot2]⟩
    have t : perp (p-q) ≠ 0 := by
      intro e
      have u := congrArg Prod.fst e
      have v := congrArg Prod.snd e
      simp [perp,sub_eq_zero] at u v
      exact a (Prod.ext v u.symm)
    exact ⟨_,Compass.normalized t,by simp [Compass.unit,dot2,perp]; ring⟩
  obtain ⟨n,t,e⟩ := k
  obtain ⟨x,hx,y,hy,b⟩ := h n t
  by_contra! z
  have f (u : V2) (a : u ∈ s) : u = p ∨ u = q := or_iff_not_imp_left.mpr (z u a)
  rcases f x hx with rfl|rfl <;> rcases f y hy with rfl|rfl <;>
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at b e <;> linarith

structure Perimeter (xs : List V2) : Prop where
  rich : Three (corners xs)
  circuit : ∃ p, xs.head? = some p ∧ Trail (StrictSide (corners xs)) xs p

variable {xs : List V2} {p q x : V2} {S : Set V2} {W T : V2 → V2 → Prop}

theorem Along.together (a : Along W p xs) (b : Along T p xs) :
    Along (fun x y => W x y ∧ T x y) p xs := by
  induction xs generalizing p with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨⟨a.1,b.1⟩,ih a.2 b.2⟩

theorem Along.walks (a : Along W p (xs ++ [q])) (u : p ∈ S) (v : q ∈ S)
    (r : ∀ x ∈ xs, x ∈ S) :
    let step := fun x y => x ∈ S ∧ y ∈ S ∧ W x y
    ∀ x ∈ p :: xs, ReflTransGen step p x ∧ ReflTransGen step x q := by
  induction xs generalizing p with
  | nil =>
    simp only [List.mem_singleton,List.nil_append,Along] at a ⊢
    rintro _ rfl
    exact ⟨.refl,.single ⟨u,v,a.1⟩⟩
  | cons y ys ih =>
    have t := r y (by simp)
    have b := ih a.2 t (fun x e => r x (by simp [e]))
    dsimp only
    intro x e
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨.refl,.head ⟨u,t,a.1⟩ (b _ (List.mem_cons_self ..)).2⟩
    · exact ⟨.head ⟨u,t,a.1⟩ (b _ e).1,(b _ e).2⟩

namespace Perimeter
variable (h : Perimeter xs)

def edge (xs : List V2) (x y : V2) := x ∈ corners xs ∧ y ∈ corners xs ∧ StrictSide (corners xs) x y

theorem any {s : Set V2} (r : Three s) (a : StrictSide s p q) : p ≠ q := by
  rintro rfl
  obtain ⟨x,hx,d,_⟩ := r p p
  have f := ((a x hx).resolve_left d).resolve_left d
  simp [det] at f

theorem unique {s : Set V2} (r : Three s) (a : StrictSide s p q)
    (b : StrictSide s p x) (v : q ∈ s) (u : x ∈ s) : q = x := by
  by_contra d
  have e := ((a x u).resolve_left (any r b).symm).resolve_left (Ne.symm d)
  have f := ((b q v).resolve_left (any r a).symm).resolve_left d
  change 0 < Plane.det (q-p) (x-p) at e
  change 0 < Plane.det (x-p) (q-p) at f
  rw [Compass.antipode] at f
  linarith

include h

theorem walks (u : p ∈ corners xs) (v : q ∈ corners xs) : ReflTransGen (edge xs) p q := by
  obtain ⟨a,t,g⟩ := h.circuit
  cases xs with
  | nil => simp at t
  | cons b l =>
    obtain rfl : a = b := (by simpa using t : b = a).symm
    have e : a ∈ corners (a::l) := List.mem_cons_self ..
    have w := Along.walks (W := StrictSide (corners (a::l))) (xs := l) g e e
      (fun z f => List.mem_cons_of_mem _ f)
    exact (w p u).2.trans (w q v).1

theorem next_exists (hp : p ∈ corners xs) : ∃ q, edge xs p q := by
  obtain ⟨z,v,d,_⟩ := h.rich p p
  rcases (h.walks hp v).cases_head with eq|⟨a,e,_⟩
  · exact (d eq.symm).elim
  · exact ⟨a,e⟩

theorem prior_exists (hp : p ∈ corners xs) : ∃ q, edge xs q p := by
  obtain ⟨z,v,d,_⟩ := h.rich p p
  rcases (h.walks v hp).cases_tail with eq|⟨a,_,e⟩
  · exact (d eq.symm).elim
  · exact ⟨a,e⟩

end Perimeter
end VertexDecision.Lock.Plate

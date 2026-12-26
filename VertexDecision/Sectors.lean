import VertexDecision.Genealogy
import VertexDecision.OpenDrawing

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare
open scoped Classical

variable {U K R : Type} {A : Pins U K R} (P : A.Ancestry) (X : A.Bottom → V2)

def accepts (n : V2) (I : Set ℝ) := ∀ m ∈ I, 0 < n.1 + n.2*m

def strictly (n p q : V2) := dot2 n p < dot2 n q

structure Sectors (I : U → Set ℝ) : Prop where
  narrow : ∀ u v, P.Child u v → I v ⊆ I u
  inside : ∀ v, v ≠ P.root → ∀ n, accepts n (I v) →
    ∀ x, A.owner x = v → x ≠ P.entry v →
    strictly n (A.site X (P.entry v)) (A.site X x)
  exit : ∀ u v, P.Child u v → ∃ n, accepts n (I v) ∧
    ∀ x, A.owner x = u → x ≠ P.port v → strictly n (A.site X x) (A.site X (P.port v))
  apart : ∀ p a b, P.Child p a → P.Child p b → a ≠ b → ∃ n,
    accepts n (I a) ∧ accepts (-n) (I b) ∧ strictly n (A.site X (P.port b)) (A.site X (P.port a))

variable {P X} {I : U → Set ℝ}

theorem split_reverse {u v : U} (h : A.splitAt u v X) : A.splitAt v u X := by
  obtain ⟨n,c,f,g⟩ := h
  have e (p : V2) : dot2 (-n) p = -dot2 n p := by simp [dot2,add_comm]
  refine ⟨-n,-c,?_,?_⟩
  · intro b x
    rw [e]
    exact ⟨by linarith [(g b x).1],fun z => (g b x).2 (neg_inj.mp z)⟩
  · intro b x
    rw [e]
    exact ⟨by linarith [(f b x).1],fun z => (f b x).2 (neg_inj.mp z)⟩

theorem split_between [Fintype R] {u v : U} (n : V2) (c : ℝ)
    (h : ∀ b, A.plates.uses u b → c ≤ dot2 n (X b))
    (g : ∀ b, A.plates.uses v b → dot2 n (X b) < c)
    (y : R) (hy : A.owner y = v) : A.splitAt u v X := by
  let s := Finset.univ.filter (A.plates.uses v)
  obtain ⟨b,hb,m⟩ := Finset.exists_max_image s (fun a => dot2 n (X a))
    ⟨A.point y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨y,hy,rfl⟩⟩⟩
  have l := g b (Finset.mem_filter.mp hb).2
  refine ⟨n,(dot2 n (X b) + c)/2,?_,?_⟩
  · intro t f
    have k := h t f
    exact ⟨by linarith,fun e => (by linarith : False).elim⟩
  · intro t f
    have k := m t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩)
    exact ⟨by linarith,fun e => (by linarith : False).elim⟩

namespace Sectors
variable (h : Sectors P X I)
include h

theorem contain {a u : U} (t : P.Below a u) : I u ⊆ I a := by
  induction t with
  | refl => exact Set.Subset.rfl
  | tail _ b ih => exact (h.narrow _ _ b).trans ih

theorem downstream {a u : U} (e : a ≠ P.root) (t : P.Below a u)
    {n : V2} (f : accepts n (I a)) (x : R) (hx : A.owner x = u) :
    dot2 n (A.site X (P.port a)) ≤ dot2 n (A.site X x) ∧
    (dot2 n (A.site X (P.port a)) = dot2 n (A.site X x) → u = a ∧ x = P.entry a) := by
  have link (v : U) : A.site X (P.port v) = A.site X (P.entry v) := by
    rw [site,site,P.joint]
  induction t generalizing x with
  | refl =>
    rw [link]
    by_cases z : x = P.entry a
    · exact ⟨z ▸ le_rfl,fun _ => ⟨rfl,z⟩⟩
    · have b := h.inside a e n f x hx z
      exact ⟨le_of_lt b,fun eq => (ne_of_lt b eq).elim⟩
  | @tail p v t g ih =>
    have s := h.contain (t.tail g)
    have l := ih (P.port v) ((P.source v).trans g.2)
    have r : dot2 n (A.site X (P.port v)) ≤ dot2 n (A.site X x) := by
      rw [link]
      by_cases z : x = P.entry v
      · rw [z]
      · exact le_of_lt (h.inside v g.1 n (fun _ k => f _ (s k)) x hx z)
    refine ⟨l.1.trans r,fun eq => ?_⟩
    obtain ⟨pe,ve⟩ := l.2 (le_antisymm l.1 (r.trans_eq eq.symm))
    have z := P.joint v
    rw [ve] at z
    have prev : P.entry v ≠ P.entry a := fun w =>
      (P.increases g).ne (by rw [pe,← P.host v,w,P.host])
    have diff : P.port a ≠ P.entry a := fun w =>
      (P.before a e).ne (congrArg P.depth ((P.source a).symm.trans ((congrArg A.owner w).trans (P.host a))))
    have m := A.plates.one_other prev.symm diff.symm z.symm (P.joint a)
    have less := P.before a e
    have up := P.increases g
    have same := (P.host v).symm.trans ((congrArg A.owner m).trans (P.source a))
    rw [pe,same] at up
    omega

end Sectors
end VertexDecision.Cap.Pins

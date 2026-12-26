import Mathlib.Analysis.LocallyConvex.Separation
import Flare.Unfolding

noncomputable section
namespace VertexDecision
open Flare

def Flat (A : Set V2) :=
  ∃ n : V2, ∃ t : ℝ, n ≠ 0 ∧ ∀ p ∈ A, dot2 n p = t

def Halfplanes (A B : Set V2) :=
  ∃ n : V2, ∃ t : ℝ, n ≠ 0 ∧ (∀ p ∈ A, dot2 n p ≤ t) ∧ ∀ p ∈ B, t ≤ dot2 n p

def Apart (A B : Set V2) := Flat A ∨ Flat B ∨ Halfplanes A B

private def eval (n : V2) : V2 →L[ℝ] ℝ where
  toFun := dot2 n
  map_add' := by intros; simp [dot2]; ring
  map_smul' := by intros; simp [dot2]; ring
  cont := by unfold dot2; fun_prop

private theorem line_no_open {S : Set V2} (o : IsOpen S) (p : S.Nonempty)
    {n : V2} {t : ℝ} (nz : n ≠ 0) (h : ∀ x ∈ S, dot2 n x = t) : False := by
  have ne : eval n ≠ 0 := by
    intro bad
    have u := DFunLike.congr_fun bad ((1,0) : V2)
    have v := DFunLike.congr_fun bad ((0,1) : V2)
    apply nz
    exact Prod.ext (by simpa [eval,dot2] using u) (by simpa [eval,dot2] using v)
  have opened := (eval n).isOpenMap_of_ne_zero ne S o
  have e : eval n '' S = {t} := by
    ext y
    constructor
    · rintro ⟨x,m,rfl⟩
      exact h x m
    · rintro rfl
      obtain ⟨x,m⟩ := p
      exact ⟨x,m,h x m⟩
  rw [e] at opened
  exact not_isOpen_singleton _ opened

private theorem flat_of_empty {A : Set V2} (h : ¬(interior (convexHull ℝ A)).Nonempty) :
    Flat A := by
  by_cases two : ∃ x ∈ A, ∃ y ∈ A, x ≠ y
  · obtain ⟨x,hx,y,hy,ne⟩ := two
    let n : V2 := (-(y-x).2,(y-x).1)
    refine ⟨n,dot2 n x,?_,?_⟩
    · intro bad
      have hn := congrArg Prod.fst bad
      have hm := congrArg Prod.snd bad
      simp [n] at hn hm
      apply ne
      exact Prod.ext (by linarith) (by linarith)
    · intro z hz
      by_contra bad
      have det : Plane.det (y-x) (z-x) ≠ 0 := by
        intro e
        apply bad
        simp only [n, dot2, Prod.fst_sub, Prod.snd_sub, Plane.det] at *
        linear_combination e
      apply h
      exact ⟨_,OpenTriangle.mem_interior (convex_convexHull ℝ A)
        (subset_convexHull ℝ A hx) (subset_convexHull ℝ A hy) (subset_convexHull ℝ A hz)
        det ⟨1/3,1/3,by norm_num,by norm_num,by norm_num,rfl⟩⟩
  · push Not at two
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨(1,0),0,by simp,by simp⟩
    · exact ⟨(1,0),dot2 (1,0) x,by simp,fun y hy => congrArg _ (two y hy x hx)⟩

theorem separation_iff (A B : Set V2) :
    Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B)) ↔ Apart A B := by
  let S := convexHull ℝ A
  let T := convexHull ℝ B
  have s : Convex ℝ S := convex_convexHull _ _
  have t : Convex ℝ T := convex_convexHull _ _
  constructor
  · intro dis
    by_cases a : (interior S).Nonempty
    swap
    · exact .inl (flat_of_empty a)
    by_cases b : (interior T).Nonempty
    swap
    · exact .inr (.inl (flat_of_empty b))
    obtain ⟨f,u,lo,hi⟩ := geometric_hahn_banach_open_open s.interior isOpen_interior
      t.interior isOpen_interior dis
    let n : V2 := (f (1,0), f (0,1))
    have coord (p : V2) : dot2 n p = f p := by
      have e : p.1 • ((1,0) : V2) + p.2 • ((0,1) : V2) = p := by
        ext <;> simp
      calc
        dot2 n p = f (p.1 • ((1,0) : V2) + p.2 • ((0,1) : V2)) := by
          rw [map_add, map_smul, map_smul]
          simp only [dot2,n,smul_eq_mul]
          ring
        _ = _ := congrArg f e
    right; right
    refine ⟨n,u,?_,?_,?_⟩
    · intro hn
      obtain ⟨x,hx⟩ := a
      obtain ⟨y,hy⟩ := b
      have bad := (lo x hx).trans (hi y hy)
      rw [← coord,← coord,hn] at bad
      simp [dot2] at bad
    · intro x hx
      rw [coord]
      have incl : closure (interior S) ⊆ {p | f p ≤ u} :=
        closure_minimal (fun z hz => (lo z hz).le) (isClosed_le f.continuous continuous_const)
      rw [s.closure_interior_eq_closure_of_nonempty_interior a] at incl
      exact incl (subset_closure (subset_convexHull ℝ A hx))
    · intro y hy
      rw [coord]
      have incl : closure (interior T) ⊆ {p | u ≤ f p} :=
        closure_minimal (fun z hz => (hi z hz).le) (isClosed_le continuous_const f.continuous)
      rw [t.closure_interior_eq_closure_of_nonempty_interior b] at incl
      exact incl (subset_closure (subset_convexHull ℝ B hy))
  · intro test
    rw [Set.disjoint_left]
    intro x hx hy
    rcases test with ⟨n,u,ne,l⟩|⟨n,u,ne,l⟩|⟨n,u,ne,l,r⟩
    · have c : S ⊆ {p | dot2 n p = u} :=
        convexHull_min (fun y m => l y m) (convex_hyperplane (eval n).isLinear u)
      exact line_no_open isOpen_interior ⟨x,hx⟩ ne (fun _ m => c (interior_subset m))
    · have c : T ⊆ {p | dot2 n p = u} :=
        convexHull_min (fun y m => l y m) (convex_hyperplane (eval n).isLinear u)
      exact line_no_open isOpen_interior ⟨x,hy⟩ ne (fun _ m => c (interior_subset m))
    · have c : S ⊆ {p | dot2 n p ≤ u} :=
        convexHull_min (fun y m => l y m) (convex_halfSpace_le (eval n).isLinear u)
      have d : T ⊆ {p | u ≤ dot2 n p} :=
        convexHull_min (fun y m => r y m) (convex_halfSpace_ge (eval n).isLinear u)
      exact line_no_open (isOpen_interior.inter isOpen_interior) ⟨x,hx,hy⟩ ne
        (fun _ m => le_antisymm (c (interior_subset m.1)) (d (interior_subset m.2)))

end VertexDecision

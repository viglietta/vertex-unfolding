import VertexDecision.Template

noncomputable section
namespace VertexDecision.Lock
open Flare
open VertexDecision.Slide (Axes)

variable {A B K L M : Set V2} {u v p : V2} {s h : ℝ} {i j : End}

def localAt (u v p z : V2) := (dot2 u (z-p), dot2 v (z-p))

theorem localAt_inverse (axes : Axes u v) (x : V2) :
    p + place u v (localAt u v p x) = x := by
  rw [localAt,expand axes,add_sub_cancel]

theorem localAt_place (axes : Axes u v) (x : V2) :
    localAt u v p (p + place u v x) = x := by
  have a := axes.first
  have b := axes.second
  have c := axes.perp
  simp only [sq2,dot2] at a b c
  rw [localAt,add_sub_cancel_left]
  apply Prod.ext <;> simp [dot2,place]
  · linear_combination x.1 * a + x.2 * c
  · linear_combination x.2 * b + x.1 * c

theorem localAt_dist (axes : Axes u v) (x y : V2) :
    sq2 (localAt u v p x - localAt u v p y) = sq2 (x-y) := by
  rw [←axes.square (x-y)]
  simp [localAt,sq2,dot2]
  ring

theorem localAt_apart (axes : Axes u v) (h : Apart A B) :
    Apart (localAt u v p '' A) (localAt u v p '' B) := by
  have nz (n : V2) (ne : n ≠ 0) : localAt u v 0 n ≠ 0 := by
    intro bad
    have a := localAt_inverse (p := 0) axes n
    simp [bad,place] at a
    exact ne a.symm
  have dual (n x : V2) :
      dot2 (localAt u v 0 n) (localAt u v p x) = dot2 n x - dot2 n p := by
    calc
      _ = dot2 (place u v (localAt u v 0 n)) (x-p) := by
        simp [localAt,place,dot2]
        ring
      _ = _ := by
        rw [show place u v (localAt u v 0 n) = n by simpa using localAt_inverse (p := 0) axes n]
        simp [dot2]
        ring
  have flat (S : Set V2) (f : Flat S) : Flat (localAt u v p '' S) := by
    obtain ⟨n,t,k,e⟩ := f
    refine ⟨localAt u v 0 n,t-dot2 n p,nz _ k,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [dual,e _ hx]
  rcases h with f|f|⟨n,t,k,l,r⟩
  · exact .inl (flat A f)
  · exact .inr (.inl (flat B f))
  right; right
  refine ⟨localAt u v 0 n,t-dot2 n p,nz _ k,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [dual]
    exact sub_le_sub (l _ hx) le_rfl
  · rintro _ ⟨x,hx,rfl⟩
    rw [dual]
    exact sub_le_sub (r _ hx) le_rfl

theorem localAt_tag {q : V2} (axes : Axes u v) (hk : TagCopy s h q K) :
    TagCopy s h (localAt u v p q) (localAt u v p '' K) := by
  obtain ⟨g,o,d,e⟩ := hk
  refine ⟨localAt u v p ∘ g,by simp [o],?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,d ⟨x,hx,rfl⟩,rfl⟩
  · intro x hx y hy
    simp only [Function.comp_apply,localAt_dist axes,e _ hx _ hy]

theorem forced_bond {f g : V2 → V2} (pos : 0 < s) (sm : s ≤ 1/10000)
    (ha : reference s i true ⊆ A) (hb : reference s j false ⊆ B)
    (ra : Rigid A f) (rb : Rigid B g) (pivot : g 0 = f 0)
    (hk : TagCopy s h (f (short s)) K) (hl : TagCopy s h (g (short s)) L)
    (hm : TagCopy s h (f (long s)) M)
    (ba : Apart (g '' B) (f '' A)) (ak : Apart (f '' A) K)
    (bl : Apart (g '' B) L) (am : Apart (f '' A) M)
    (kb : Apart K (g '' B)) (la : Apart L (f '' A)) (mb : Apart M (g '' B))
    (kl : Apart K L) :
    ∃ u v, Axes u v ∧ (∀ x ∈ A, f x = f 0 + place u v x) ∧
      (∀ y ∈ B, g y = f 0 - place u v y) := by
  have o : 0 ∈ A := ha (by simp [reference])
  have l : short s ∈ A := ha (by simp [reference])
  have r : shortBack s ∈ A := ha (by simp [reference])
  have d : det (short s) (shortBack s) ≠ 0 := by
    have eq : det (short s) (shortBack s) = -eta s := by simp [det,short,shortBack]; ring
    rw [eq]
    exact neg_ne_zero.mpr (by unfold eta; positivity)
  obtain ⟨u,v,axes,f_eq⟩ := orientation ra o l r d
  let t := localAt u v (f 0)
  let G := t ∘ g
  have normalize (x : V2) (hx : x ∈ A) : t (f x) = x := by
    rw [f_eq x hx]
    exact localAt_place axes _
  have a : reference s i true ⊆ t '' (f '' A) := by
    intro x hx
    exact ⟨f x,⟨x,ha hx,rfl⟩,normalize _ (ha hx)⟩
  have b : G '' B ⊆ t '' (g '' B) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨g x,⟨x,hx,rfl⟩,rfl⟩
  have rho : Rigid B G := by
    intro x hx y hy
    simp only [G,Function.comp_apply,t,localAt_dist axes,rb _ hx _ hy]
  have zero : G 0 = 0 := by
    change t (g 0) = 0
    rw [pivot,normalize _ o]
  have k : TagCopy s h (short s) (t '' K) := by
    have eq := localAt_tag (p := f 0) axes hk
    rw [show localAt u v (f 0) (f (short s)) = short s from normalize _ l] at eq
    exact eq
  have m : TagCopy s h (long s) (t '' M) := by
    have eq := localAt_tag (p := f 0) axes hm
    rw [show localAt u v (f 0) (f (long s)) = long s from normalize _ (ha (by simp [reference]))] at eq
    exact eq
  have lock := rigid_seam pos sm a hb b rho zero k (localAt_tag axes hl) m
    (localAt_apart axes ba) (localAt_apart axes ak) (localAt_apart axes bl)
    (localAt_apart axes am) (localAt_apart axes kb) (localAt_apart axes la)
    (localAt_apart axes mb) (localAt_apart axes kl)
  refine ⟨u,v,axes,f_eq,?_⟩
  intro y hy
  have loc : localAt u v (f 0) (g y) = -y := lock _ hy
  have z := localAt_inverse (p := f 0) axes (g y)
  rw [loc,show place u v (-y) = -place u v y by simp [place,add_comm],←sub_eq_add_neg] at z
  exact z.symm

end VertexDecision.Lock

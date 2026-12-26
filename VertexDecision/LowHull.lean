import VertexDecision.Cell

noncomputable section
namespace VertexDecision.Slice
open Flare Plane Cell

def Flat (f : V2 → ℝ) := ∀ x y : V2, ∀ a b : ℝ, a+b=1 →
  f (a • x + b • y) = a*f x + b*f y

theorem linear (n : V2) (c : ℝ) : Flat (fun x => dot2 n x - c) := by
  intro x y a b h
  simp only [dot2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination c * h

theorem through (a b : V2) : Flat (Cell.turn a b) := by
  intro x y c d h
  rw [show d = 1 - c from by linarith]
  simp [Cell.turn,det]
  ring

theorem neg {f} (h : Flat f) : Flat (fun x => -f x) := by
  intro x y a b e
  dsimp only
  rw [h _ _ _ _ e]
  ring

variable {V : Type} {Y : V → V2} {S T P Q : Set V}

def Cuts (Y : V → V2) (S T : Set V) :=
  ∃ f : V2 → ℝ, Flat f ∧ (∀ i ∈ S, 0 ≤ f (Y i) ∧ (f (Y i)=0 → i ∈ T)) ∧
    (∀ i ∈ T, f (Y i) ≤ 0 ∧ (f (Y i)=0 → i ∈ S))

theorem Cuts.symm (h : Cuts Y S T) : Cuts Y T S := by
  obtain ⟨f,g,l,r⟩ := h
  exact ⟨_,neg g,fun i v => ⟨neg_nonneg.mpr (r i v).1,fun e => (r i v).2 (neg_eq_zero.mp e)⟩,
    fun i v => ⟨neg_nonpos.mpr (l i v).1,fun e => (l i v).2 (neg_eq_zero.mp e)⟩⟩

def Meet (Y : V → V2) (S T : Set V) := ∀ x,
  x ∈ convexHull ℝ (Y '' S) → x ∈ convexHull ℝ (Y '' T) → x ∈ convexHull ℝ (Y '' (S ∩ T))

theorem high (f : V2 → ℝ) (g : Flat f) (L : Set V2) (K : Set V2)
    (h : ∀ x ∈ L, 0 ≤ f x ∧ (f x = 0 → x ∈ K))
    {x : V2} (p : x ∈ convexHull ℝ L) :
    0 ≤ f x ∧ (f x = 0 → x ∈ convexHull ℝ K) := by
  let U := {x | 0 ≤ f x ∧ (f x = 0 → x ∈ convexHull ℝ K)}
  have cv : Convex ℝ U := by
    rintro y ⟨ly,ey⟩ z ⟨lz,ez⟩ a b ha hb s
    rw [Set.mem_ofPred_eq,g _ _ _ _ s]
    have u := mul_nonneg ha ly
    have v := mul_nonneg hb lz
    refine ⟨add_nonneg u v,?_⟩
    intro e
    by_cases pa : a = 0
    · have t : b = 1 := by simpa [pa] using s
      rw [pa,t,zero_smul,one_smul,zero_add]
      exact ez (by simpa [pa,t] using e)
    by_cases pb : b = 0
    · have t : a = 1 := by simpa [pb] using s
      rw [pb,t,zero_smul,one_smul,add_zero]
      exact ey (by simpa [pb,t] using e)
    exact convex_convexHull ℝ K (ey ((mul_eq_zero.mp (by linarith : a*f y=0)).resolve_left pa))
      (ez ((mul_eq_zero.mp (by linarith : b*f z=0)).resolve_left pb)) ha hb s
  exact convexHull_min (show L ⊆ U from fun y hy => ⟨(h y hy).1,fun e =>
    subset_convexHull ℝ K ((h y hy).2 e)⟩) cv p

theorem Cuts.narrow (h : Cuts Y S T) (a : P ⊆ S) (b : Q ⊆ T) {x : V2}
    (p : x ∈ convexHull ℝ (Y '' P)) (q : x ∈ convexHull ℝ (Y '' Q)) :
    x ∈ convexHull ℝ (Y '' (P ∩ T)) := by
  obtain ⟨f,g,l,r⟩ := h
  have hp : 0 ≤ f x ∧ (f x = 0 → x ∈ convexHull ℝ (Y '' (P ∩ T))) := by
    apply high f g _ _ _ p
    rintro _ ⟨i,m,rfl⟩
    exact ⟨(l i (a m)).1,fun e => ⟨i,⟨m,(l i (a m)).2 e⟩,rfl⟩⟩
  have hq : 0 ≤ -f x := by
    apply (high _ (neg g) _ Set.univ _ q).1
    rintro _ ⟨i,m,rfl⟩
    exact ⟨neg_nonneg.mpr (r i (b m)).1,fun _ => Set.mem_univ _⟩
  exact hp.2 (le_antisymm (neg_nonneg.mp hq) hp.1)

theorem Cuts.meet (h : Cuts Y S T) : Meet Y S T :=
  fun _ p q => h.narrow (Set.Subset.refl _) (Set.Subset.refl _) p q

def Few (S : Set V) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a=b ∨ a=c ∨ b=c

theorem squeezed (few : Few S) (inj : Set.InjOn Y S)
    (ps : P ⊆ S) (qs : Q ⊆ S) {x : V2}
    (p : x ∈ convexHull ℝ (Y '' P)) (q : x ∈ convexHull ℝ (Y '' Q)) :
    x ∈ convexHull ℝ (Y '' (P ∩ Q)) := by
  by_cases m : P ⊆ Q
  · rwa [Set.inter_eq_left.mpr m]
  by_cases n : Q ⊆ P
  · rwa [Set.inter_eq_right.mpr n]
  obtain ⟨a,pa,qa⟩ := Set.not_subset.mp m
  obtain ⟨b,qb,pb⟩ := Set.not_subset.mp n
  have ea : P ⊆ {a} := by
    intro c h
    rcases few a (ps pa) b (qs qb) c (ps h) with e|e|e
    · exact (pb (e ▸ pa)).elim
    · exact e.symm
    · exact (pb (e.symm ▸ h)).elim
  have eb : Q ⊆ {b} := by
    intro c h
    rcases few a (ps pa) b (qs qb) c (qs h) with e|e|e
    · exact (pb (e ▸ pa)).elim
    · exact (qa (e.symm ▸ h)).elim
    · exact e.symm
  have q₁ : x ∈ convexHull ℝ (Y '' {a}) := convexHull_mono (Set.image_mono ea) p
  have q₂ : x ∈ convexHull ℝ (Y '' {b}) := convexHull_mono (Set.image_mono eb) q
  simp at q₁ q₂
  exact (pb ((inj (ps pa) (qs qb) (q₁.symm.trans q₂)) ▸ pa)).elim

theorem Cuts.restrict (h : Cuts Y S T) (few : Few (S ∩ T)) (inj : Set.InjOn Y S)
    (ps : P ⊆ S) (qt : Q ⊆ T) : Meet Y P Q := by
  intro x p q
  have a := h.narrow ps qt p q
  have b := h.symm.narrow qt ps q p
  have k := squeezed few (inj.mono Set.inter_subset_left)
    (show P ∩ T ⊆ S ∩ T from fun _ i => ⟨ps i.1,i.2⟩)
    (show Q ∩ S ⊆ S ∩ T from fun _ i => ⟨i.2,qt i.1⟩) a b
  exact convexHull_mono (Set.image_mono (show P ∩ T ∩ (Q ∩ S) ⊆ P ∩ Q from
    fun _ i => ⟨i.1.1,i.2.1⟩)) k

end VertexDecision.Slice

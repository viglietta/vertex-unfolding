import VertexDecision.WallSpacing
import Flare.SectionsHull

noncomputable section
namespace VertexDecision.Slice
open Flare Flare.Plane Flare.Sections

variable {I : Type} {d : ℝ} {f g : V3 → Prop} {x : V3} {S T : Set I} {Z : I → V3}

def Joint (f g : V3 → Prop) := ∀ x, Hull f x → Hull g x → Hull (fun y => f y ∧ g y) x

theorem Joint.symm (k : Joint f g) : Joint g f :=
  fun _ p q => Hull.mono (fun _ a => a.symm) (k _ q p)

theorem Joint.refl (f : V3 → Prop) : Joint f f := fun _ p _ => Hull.mono (fun _ a => ⟨a,a⟩) p

theorem in_plane (l : Form) (e : ∀ x, f x → l.atPt x = 0) (u : Hull f x) : l.atPt x = 0 := by
  induction u with
  | vertex t => exact e _ t
  | between _ _ _ _ _ p q => rw [affine,p,q,mul_zero,mul_zero,add_zero]

theorem recover_mix (d t : ℝ) (x y : V3) :
    recover d ((1-t) • x + t • y) = (1-t) • recover d x + t • recover d y := by
  ext <;> simp [recover,squeeze,Separation.xy]
  ring

theorem over {Y : I → V2} (e : ∀ i, recover d (Z i) = Y i)
    (p : ∀ x, f x → ∃ i ∈ S, Z i = x) (u : Hull f x) :
    recover d x ∈ convexHull ℝ (Y '' {i | i ∈ S ∧ f (Z i)}) := by
  induction u with
  | vertex t =>
    obtain ⟨i,m,rfl⟩ := p _ t
    exact subset_convexHull ℝ _ ⟨i,⟨m,t⟩,(e i).symm⟩
  | between t a b _ _ j k =>
    rw [recover_mix]
    exact convex_convexHull ℝ _ j k (sub_nonneg.mpr b.le) a.le (sub_add_cancel _ _)

theorem projects {Y : I → V2} (e : ∀ i, recover d (Z i) = Y i)
    (p : ∀ i ∈ S, f (Z i)) {y : V2} (u : y ∈ convexHull ℝ (Y '' S)) :
    ∃ x, Hull f x ∧ recover d x = y := by
  let Q := {w | ∃ x, Hull f x ∧ recover d x = w}
  have c : Convex ℝ Q := by
    apply convex_iff_forall_pos.mpr
    rintro _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩ v w hv hw m
    rw [show v=1-w by linarith]
    exact ⟨_,.between w hw (by linarith) a b,recover_mix _ _ _ _⟩
  apply convexHull_min _ c u
  rintro _ ⟨i,m,rfl⟩
  exact ⟨_,.vertex (p i m),e i⟩

theorem lifted {Y : I → V2} (e : ∀ i, recover d (Z i) = Y i)
    (p : ∀ x, f x → ∃ i ∈ S, Z i = x) (q : ∀ x, g x → ∃ i ∈ T, Z i = x)
    (sep : Separate Y S T) (hd : 0 < d) (l : Form) (c : l.c ≠ 0)
    (flat : ∀ x, f x → l.atPt x = 0) : Joint f g := by
  intro x u v
  have k := sep.piece (P := {i | i ∈ S ∧ f (Z i)}) (Q := {i | i ∈ T ∧ g (Z i)}) (fun _ a => a.1) (fun _ a => a.1) _ (over e p u) (over e q v)
  obtain ⟨y,w,t⟩ := projects (S := {i | i ∈ S ∧ f (Z i)} ∩ {i | i ∈ T ∧ g (Z i)}) (f := fun z => f z ∧ g z) e (fun i h => ⟨h.1.2,h.2.2⟩) k
  have ey := in_plane l flat (Hull.mono (fun _ h => h.1) w)
  have ex := in_plane l flat u
  have i : y.1 = x.1 := congrArg (@Prod.fst ℝ ℝ) t
  have j : y.2.1 = x.2.1 :=
    mul_left_cancel₀ (inv_ne_zero hd.ne') (congrArg Prod.snd t : d⁻¹*y.2.1 = d⁻¹*x.2.1)
  have n : y.2.2 = x.2.2 := by
    apply mul_left_cancel₀ c
    unfold Form.atPt at ey ex
    rw [i,j] at ey
    linarith
  exact (show y=x from Prod.ext i (Prod.ext j n)) ▸ w

theorem singleton {Y : I → V2} (e : ∀ i, recover d (Z i) = Y i)
    (p : ∀ x, f x → ∃ i ∈ S, Z i = x) (sep : Separate Y S T) {i : I}
    (t : i ∈ T) (u : Hull f (Z i)) : f (Z i) := by
  have k := sep.piece (P := {i | i ∈ S ∧ f (Z i)}) (fun _ a => a.1) (Set.singleton_subset_iff.mpr t) _ (over e p u)
    (subset_convexHull ℝ _ ⟨i,rfl,(e i).symm⟩)
  by_contra n
  have a : {j | j ∈ S ∧ f (Z j)} ∩ {i} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨_,b⟩,rfl⟩
    exact n b
  simp [a] at k

end VertexDecision.Slice

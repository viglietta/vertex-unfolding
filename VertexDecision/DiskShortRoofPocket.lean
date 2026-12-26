import VertexDecision.DiskShortRoofEnvelope
import VertexDecision.DiskBridge

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

variable {M B r a : ℝ} {p l x y : V2} {S T : Set V2}

def near (t : ℝ) (x : V2) := {z : V2 | ‖z-x‖ ≤ t/8}

theorem near_iff : y ∈ near t x ↔ y ∈ DiskStrict.square t x := by
  simp [near,DiskStrict.square,Prod.norm_def,max_le_iff]

def flip (b : Bool) (x : V2) : V2 := (if b then -x.1 else x.1,x.2)

@[simp] theorem flip_height (b : Bool) (x : V2) : (flip b x).2 = x.2 := rfl

theorem flip_back (b : Bool) (x : V2) : flip b (flip b x) = x := by cases b <;> simp [flip]

theorem flip_norm (b : Bool) (x y : V2) : ‖flip b x-flip b y‖ = ‖x-y‖ := by
  cases b <;> simp [flip,Prod.norm_def]
  rw [neg_add_eq_sub,abs_sub_comm y.1]

theorem flip_near (b : Bool) : y ∈ near t (flip b x) ↔ flip b y ∈ near t x := by
  change ‖y-flip b x‖ ≤ t/8 ↔ ‖flip b y-x‖ ≤ t/8
  rw [← flip_norm b y,flip_back]

def roof (M : ℝ) (x y : V2) :=
  ∀ k : ℝ, |k| ≤ 1/(1000*M) → DiskStrict.Exposed (k,1) x y

theorem roof.flip {b : Bool} (h : roof M x y) :
    roof M (Roof.flip b x) (Roof.flip b y) := by
  cases b
  · simpa [Roof.flip]
  intro k hk
  have z := h (-k) (by rwa [abs_neg])
  simp only [DiskStrict.Exposed,dot2,Roof.flip,ite_true,mul_neg,neg_mul] at z ⊢
  exact ⟨z.1,fun e => congrArg (Roof.flip true) (z.2 e)⟩

structure Jar (M t : ℝ) (o : Index) where
  full : Set V2
  atPin : Index → V2
  accepts : Index → Prop
  start : accepts o
  cover : ∀ i, atPin i ∈ full
  bounded : ∀ y ∈ full, ‖y-atPin o‖ ≤ 162000*M*t
  top : ∀ y ∈ full, roof M (atPin o) y ∨ y.2+3*t/8 < (atPin o).2
  free : ∀ i, i ≠ o → ∀ y ∈ near t (atPin i), y.2+3*t/8 < (atPin o).2
  gap : ∀ i j, i ≠ j → Disjoint (near t (atPin i)) (near t (atPin j))
  high : ∀ i, accepts i → ∀ y ∈ near t (atPin i), y ∈ full →
    y.2 ≤ (atPin i).2 ∧ (y.2 = (atPin i).2 → y = atPin i)

def body (c : Profile) (D : ShortBand.Panel → Pt → V2) : Set V2 :=
  {x | ∃ f, x ∈ shape c D f}

variable {s : Path c t W o z} {D : ShortBand.Panel → Pt → V2}

def Stage.jar (h : Stage s D) (nearby : c.Close t) (ok : c.C.Valid q)
    (tp : 0 < t) (top : Apex c q t W) (tr : triangle c o) (b : Bool) : Jar c.C.M t o where
  full := flip b '' body c D
  atPin i := flip b (seat c D i)
  accepts := triangle c
  start := tr
  cover i := ⟨_,⟨_,shape_on i⟩,rfl⟩
  bounded := by
    rintro _ ⟨x,⟨f,hx⟩,rfl⟩
    rw [flip_norm]
    exact h.extent nearby ok tp top f x hx
  top := by
    rintro _ ⟨x,⟨f,hx⟩,rfl⟩
    by_cases e : f = side o
    · subst f
      exact .inl (roof.flip (fun _ small => h.tilted nearby ok tp tr small x hx))
    right
    simp only [flip_height]
    linarith only [(h.places nearby ok tp).above,h.ceiling nearby ok tp f e _ hx]
  free := by
    intro i ne y hy
    have u := (h.places nearby ok tp).low i ne (flip b y) (near_iff.mp ((flip_near b).mp hy))
    simp only [flip_height] at u ⊢
    linarith only [u,(h.places nearby ok tp).above]
  gap := by
    intro i j ne
    exact Set.disjoint_left.mpr fun _ e f => Set.disjoint_left.mp ((h.places nearby ok tp).apart i j ne)
      (near_iff.mp ((flip_near b).mp e)) (near_iff.mp ((flip_near b).mp f))
  high := by
    rintro i tri _ hy ⟨x,⟨f,hx⟩,rfl⟩
    by_cases e : f = side i
    · subst f
      have a := h.peak tp tri _ hx
      exact ⟨a.1,fun k => congrArg (flip b) (a.2 k)⟩
    have y := (flip_near b).mp hy
    rw [flip_back] at y
    exact (Set.disjoint_left.mp ((h.places nearby ok tp).free i f e) (near_iff.mp y) hx).elim

theorem Stage.unique (h : Stage s D) (nearby : c.Close t) (ok : c.C.Valid q)
    (tp : 0 < t) {i : Index} {f : ShortBand.Panel} (hit : seat c D i ∈ shape c D f) :
    f = side i := by
  by_contra ne
  exact Set.disjoint_left.mp ((h.places nearby ok tp).free i f ne)
    (by simp [DiskStrict.square]; positivity) hit

end VertexDecision.DiskSection.ShortBand.Profile.Roof

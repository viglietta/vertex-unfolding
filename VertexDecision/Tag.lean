import VertexDecision.Embedded

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

def Along (R : V2 → V2 → Prop) (p : V2) : List V2 → Prop
  | [] => True
  | x :: xs => R p x ∧ Along R x xs

def Around (R : V2 → V2 → Prop) (p : V2) (xs : List V2) := Along R p (xs ++ [p])

def StrictSide (A : Set V2) (p q : V2) : Prop :=
  ∀ z ∈ A, z = p ∨ z = q ∨ 0 < det (q-p) (z-p)

def GoodSide (A : Set V2) (w : ℝ) (p q : V2) : Prop :=
  StrictSide A p q ∧ sq2 (q-p) ≤ w^2

def rim (r h : ℝ) : List V2 :=
  [((10/99-h)*r,-(r/2)),(20*r/99,-r),(r/2,-r),(r,-(r/3)),
   (r,r/3),(r/2,r),(20*r/99,r),((10/99-h)*r,r/2)]

theorem rim_set (r h : ℝ) : corners (0 :: rim r h) = tagNine r h := by
  ext z
  simp only [corners,rim,tagNine,Set.mem_ofPred_eq,List.mem_cons,List.not_mem_nil,or_false,
    Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor <;> rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    simp only [true_or,or_true]

variable {r h : ℝ}

set_option maxHeartbeats 1000000 in
private theorem rim_unit (pos : 0 < h) (sm : h ≤ 1/10000) :
    Around (GoodSide (tagNine 1 h) (5/6)) 0 (rim 1 h) := by
  have hh : h^2 ≤ h := by nlinarith
  have nz : 0 ≤ h^2 := sq_nonneg h
  simp only [Around,Along,rim,List.cons_append,List.nil_append,and_true,true_or,or_true,true_and,GoodSide,
    StrictSide,tagNine,Set.forall_mem_insert,Set.forall_mem_singleton]
  repeat' apply And.intro
  all_goals
    first
    | (right; right)
      simp only [det,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero]
      linarith
    | (simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero]; linarith)

theorem Along.map {R T : V2 → V2 → Prop} {x : V2} {xs : List V2} (f : V2 → V2)
    (step : ∀ x y, R x y → T (f x) (f y)) (path : Along R x xs) : Along T (f x) (xs.map f) := by
  induction xs generalizing x with
  | nil => exact True.intro
  | cons y ys ih =>
    rw [Along] at path
    rw [List.map_cons,Along]
    exact ⟨step _ _ path.1,ih path.2⟩

theorem Around.map {R T : V2 → V2 → Prop} {x : V2} {xs : List V2} (f : V2 → V2)
    (step : ∀ x y, R x y → T (f x) (f y)) (path : Around R x xs) : Around T (f x) (xs.map f) := by
  unfold Around at *
  simpa using Along.map f step path

private theorem rim_scale (r h : ℝ) :
    (rim 1 h).map (fun x => r • x) = rim r h := by
  simp [rim]
  ring_nf
  simp

theorem tag_strict_short (scale : 0 < r) (pos : 0 < h) (sm : h ≤ 1/10000) :
    Around (GoodSide (tagNine r h) (r*5/6)) 0 (rim r h) := by
  have set_eq : (fun x => r • x) '' tagNine 1 h = tagNine r h := by
    rw [←rim_set,←rim_set]
    ext z
    change z ∈ (fun x => r • x) '' {p | p ∈ (0 :: rim 1 h)} ↔ z ∈ (0 :: rim r h)
    rw [←rim_scale r h,List.mem_cons,List.mem_map]
    simp only [Set.mem_image,Set.mem_ofPred_eq,List.mem_cons]
    constructor
    · rintro ⟨x,rfl|hx,rfl⟩
      · left; simp
      · exact .inr ⟨x,hx,rfl⟩
    · rintro (rfl|⟨x,hx,rfl⟩)
      · exact ⟨0,Or.inl rfl,smul_zero _⟩
      · exact ⟨x,Or.inr hx,rfl⟩
  have geo (x y : V2) (edge : GoodSide (tagNine 1 h) (5/6) x y) :
      GoodSide (tagNine r h) (r*5/6) (r • x) (r • y) := by
    constructor
    · intro z hz
      rw [←set_eq] at hz
      obtain ⟨w,hw,rfl⟩ := hz
      rcases edge.1 _ hw with rfl|rfl|e
      · exact .inl rfl
      · exact .inr (.inl rfl)
      right; right
      have q : det (r • y - r • x) (r • w - r • x) = r^2 * det (y-x) (w-x) := by
        simp [det]; ring
      rw [q]
      exact mul_pos (by positivity) e
    · have q : sq2 (r • y - r • x) = r^2*sq2 (y-x) := by simp [sq2,dot2]; ring
      rw [q]
      linarith [mul_le_mul_of_nonneg_left edge.2 (sq_nonneg r)]
  have out := Around.map (fun x => r • x) geo (rim_unit pos sm)
  rw [smul_zero,rim_scale] at out
  exact out

end VertexDecision.Lock.Plate

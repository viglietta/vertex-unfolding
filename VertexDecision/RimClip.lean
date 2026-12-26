import VertexDecision.RawPatch

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Filter _root_.Topology

def base : Socket → Knot
  | .inl i => .inl i
  | .inr (m,_) => .inr m

def crossing (i : Fin 6) : Socket → Prop
  | .inl j => .inl j ∈ seats i
  | .inr (m,j) => .inr m ∈ seats i ∧ ray m j ∈ seats i

instance (i : Fin 6) (x : Socket) : Decidable (crossing i x) := by
  rcases x with j|⟨m,j⟩ <;> unfold crossing <;> infer_instance

abbrev Rates := Row → Fin 3 → ℝ

namespace Frame

variable (f : Frame) (t : Cuts) (r : Rates)

def tip (d : ℝ) : Socket → V3
  | .inl i => f.raw t (.inl i)
  | .inr (m,i) => mix (f.raw t (.inr m)) (f.raw t (ray m i)) (r m i * d)

@[simp] theorem tip_zero (x : Socket) : f.tip t r 0 x = f.raw t (base x) := by
  rcases x with i|⟨m,j⟩ <;> simp [tip,base,mix]

theorem tip_cont (x : Socket) : Continuous (fun d => f.tip t r d x) := by
  rcases x with i|⟨m,j⟩ <;> simp only [tip,mix] <;> fun_prop

def rayForm (m : Row) (i : Fin 3) :=
  let l := f.wall t (opposite m i)
  ratio l (r m i * l.atPt (f.raw t (ray m i)))

def probe (m : Row) (d : ℝ) := total (f.rayForm t r m 0)
  (f.rayForm t r m 1) (f.rayForm t r m 2) d

theorem rayForm_origin (m : Row) (i : Fin 3) :
    (f.rayForm t r m i).atPt (f.raw t (.inr m)) = 0 := by
  simp [rayForm,f.equals t _ _ (station m i)]

variable {r} (pos : ∀ m i, 0 < r m i)

include pos
theorem rayForm_neighbor (m : Row) (i j : Fin 3) (d : ℝ) :
    (f.rayForm t r m i).atPt (f.tip t r d (.inr (m,j))) =
      if i = j then d else 0 := by
  rw [tip,mix_eval,rayForm_origin, mul_zero,zero_add]
  unfold rayForm
  rw [ratio_eval]
  split
  · next eq =>
    subst j
    have h := (pos m i).ne'
    have k := (f.positive t _ _ (lost m i)).ne'
    field_simp
  · next ne =>
    rw [f.equals t _ _ (kept m i j ne)]
    simp

theorem probe_at_mark (m : Row) (i : Fin 3) (d : ℝ) :
    (f.probe t r m d).atPt (f.tip t r d (.inr (m,i))) = 0 := by
  rw [probe,total_eval,f.rayForm_neighbor t pos,f.rayForm_neighbor t pos,f.rayForm_neighbor t pos]
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl <;> simp

theorem probe_pos (m : Row) (k : Knot) (ne : k ≠ .inr m) :
    0 < (f.probe t r m 0).atPt (f.raw t k) := by
  have own (i) : 0 ≤ (f.rayForm t r m i).atPt (f.raw t k) := by
    simp only [rayForm,ratio_eval]
    exact div_nonneg (f.nn t _ _) (mul_pos (pos m i) (f.positive t _ _ (lost m i))).le
  have strict (i) (e : k ∉ seats (opposite m i)) :
      0 < (f.rayForm t r m i).atPt (f.raw t k) := by
    simp only [rayForm,ratio_eval]
    exact div_pos (f.positive t _ _ e) (mul_pos (pos m i) (f.positive t _ _ (lost m i)))
  have ex : ∃ i, k ∉ seats (opposite m i) := by
    by_contra! h
    exact ne (single m k h)
  obtain ⟨i,e⟩ := ex
  rw [probe,total_eval]
  have h := strict i e
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl <;>
    linarith only [h,own 0,own 1,own 2]

theorem away : ∀ᶠ d in 𝓝 (0:ℝ), ∀ m x, base x ≠ .inr m →
    0 < (f.probe t r m d).atPt (f.tip t r d x) := by
  refine eventually_all.mpr fun m => eventually_all.mpr fun x => ?_
  by_cases e : base x = .inr m
  · exact Eventually.of_forall fun _ h => (h e).elim
  have c : Continuous (fun d => (f.probe t r m d).atPt (f.tip t r d x)) := by
    have a := f.tip_cont t r x
    unfold probe total Form.atPt
    fun_prop
  exact (Cell.keep_pos c (by simpa using f.probe_pos t pos m _ e)).mono fun _ h _ => h

omit pos in
theorem fits_old {d : ℝ} (q : ∀ m i, 0 < r m i * d ∧ r m i * d < 1)
    (i : Fin 6) (x : Socket) :
    Fits (f.wall t i) (f.tip t r d x) (crossing i x) := by
  rcases x with j|⟨m,j⟩
  · exact f.signature t i (.inl j)
  simp only [Fits,tip,crossing,mix_eval]
  constructor
  · rintro ⟨a,b⟩
    rw [f.equals t _ _ a,f.equals t _ _ b]
    ring
  · intro ne
    have p := (q m j).1
    have b := sub_pos.mpr (q m j).2
    by_cases e : .inr m ∈ seats i
    · exact add_pos_of_nonneg_of_pos (mul_nonneg b.le (f.nn t _ _))
        (mul_pos p (f.positive t _ _ fun a => ne ⟨e,a⟩))
    exact add_pos_of_pos_of_nonneg (mul_pos b (f.positive t _ _ e))
      (mul_nonneg p.le (f.nn t _ _))

end Frame
end VertexDecision.Cap.Patch

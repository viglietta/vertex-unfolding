import VertexDecision.PatchTile

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation

def edgeSide (i : Row) := ∃ j, .inl j ∈ cycle i

theorem edgeSide_iff : ∀ i, edgeSide i ↔ i = 0 ∨ i = 1 ∨ i = 2 := by
  unfold edgeSide
  decide

namespace Frame
variable (f : Frame) (t : Cuts) {r : Rates} {d : ℝ}

def ridge : Fin 3 → Form
  | 0 => f.beta
  | 1 => f.gamma
  | 2 => f.alpha

theorem ridge_graph (inside : f.Internal) (i : Fin 3) : (f.ridge i).c ≠ 0 := by
  intro flat
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
  · have p := inside.2 f.beta flat (by simp) (by simp) (by simp) (by simp)
    simp at p
  · have p := inside.2 f.gamma flat (by simp) (by simp) (by simp) (by simp)
    simp at p
  · have p := inside.2 f.alpha flat (by simp) (by simp) (by simp) (by simp)
    simp at p

theorem ridge_of_cell (short : Short r d) {i : Row} (e : edgeSide i) :
    ∃ k, ∀ p, cells (f.tip t r d) i p → (f.ridge k).atPt p = 0 := by
  have a : ∃ k : Fin 3, f.ridge k = f.wall t ⟨i.val,by omega⟩ := by
    rcases (edgeSide_iff i).mp e with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨k,h⟩ := a
  refine ⟨k,?_⟩
  rintro _ ⟨x,m,rfl⟩
  rw [h]
  exact (f.fits_old t short _ _).1 ((incidence _ _).mpr m)

private theorem apex {l : Form} {a x : V3} {b : ℝ} {u : Depth} (h : l.atPt a = 0)
    (q : b < 1) (z : l.atPt (mix (mix x a u.val) a b) = 0) : l.atPt x = 0 := by
  rw [mix_eval,mix_eval,h,mul_zero,add_zero,mul_zero,add_zero] at z
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_pos.mpr q).ne')).resolve_left u.rest.ne'

theorem reaches_apex (short : Short r d) {i : Row} (e : edgeSide i) {l : Form}
    (h : ∀ x, cells (f.tip t r d) i x → l.atPt x = 0) : l.atPt f.D = 0 := by
  rcases (edgeSide_iff i).mp e with rfl|rfl|rfl
  · exact apex (u := t.u) (a := f.A) (h _ ⟨.inl 0,by unfold member; decide,rfl⟩) (short 1 0).2
      (h _ ⟨.inr (1,0),by unfold member; decide,rfl⟩)
  · exact apex (u := t.u) (a := f.A) (h _ ⟨.inl 0,by unfold member; decide,rfl⟩) (short 1 0).2
      (h _ ⟨.inr (1,0),by unfold member; decide,rfl⟩)
  · exact apex (u := t.v) (a := f.B) (h _ ⟨.inl 1,by unfold member; decide,rfl⟩) (short 3 0).2
      (h _ ⟨.inr (3,0),by unfold member; decide,rfl⟩)

theorem across_of_apex (short : Short r d) {i : Row} (e : edgeSide i) {l : Form}
    {p : V3 → Prop} (onP : ∀ x, p x → l.atPt x = 0) (up : l.atPt f.D ≠ 0) :
    Across p (cells (f.tip t r d) i) := by
  refine ⟨l,onP,?_⟩
  by_contra! bad
  exact up (f.reaches_apex t short e bad)

end Frame

def Skew (f g : Frame) := ∀ k, (f.ridge k).atPt g.D ≠ 0

theorem Skew.across {f g : Frame} (h : Skew f g)
    (t u : Cuts) {r s : Rates} {d e : ℝ}
    (a : Frame.Short r d) (b : Frame.Short s e) {i j : Row} (p : edgeSide i) (q : edgeSide j) :
    Across (cells (f.tip t r d) i) (cells (g.tip u s e) j) := by
  obtain ⟨k,onR⟩ := f.ridge_of_cell t a p
  exact g.across_of_apex u b q onR (h k)

end VertexDecision.Cap.Patch

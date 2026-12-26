import VertexDecision.PatchSolid

noncomputable section
namespace VertexDecision.Cap.Patch.Frame
open Flare Flare.Sections


def Pairing (a b y : ℝ) := ∃ t : Depth, y = (1-t.val)*a + t.val*b

namespace Pairing
variable {a b c d u v w x y z k : ℝ}

theorem reverse (p : Pairing a b x) : Pairing b a x := by
  obtain ⟨t,h⟩ := p
  exact ⟨⟨1-t.val,t.rest,by linarith [t.lo]⟩,by dsimp;linarith⟩

theorem push (p : Pairing a b x) (s : k ≤ x) (e : a < k) : k < b := by
  obtain ⟨t,h⟩ := p
  by_contra! w
  linarith only [h,s,mul_lt_mul_of_pos_left e t.rest,mul_le_mul_of_nonneg_left w t.lo.le]

theorem pull (p : Pairing a b x) (s : x ≤ k) (e : k < b) : a < k := by
  obtain ⟨t,h⟩ := p
  by_contra! w
  linarith only [h,s,mul_lt_mul_of_pos_left e t.lo,mul_le_mul_of_nonneg_left w t.rest.le]

theorem both (p : Pairing a b x) (s : k < a) (e : k < b) : k < x := by
  obtain ⟨t,h⟩ := p
  linarith only [h,mul_lt_mul_of_pos_left e t.lo,mul_lt_mul_of_pos_left s t.rest]

theorem middle (p : Pairing d a u) (q : Pairing d b v) (r : Pairing d c w)
    (s : Pairing w u x) (t : Pairing w v y) (l : Pairing w c z)
    (o : u = -1) (ha : 1 < a) (hv : 1 < v) (hx : 1 < x) :
    1 < b ∧ 1 < c ∧ 1 < y ∧ 1 < z := by
  have d1 := p.pull (by linarith) ha
  have w1 := s.reverse.push hx.le (by linarith)
  have c1 := r.push w1.le d1
  exact ⟨q.push hv.le d1,c1,t.both w1 hv,l.both w1 c1⟩

theorem wing (p : Pairing d a u) (q : Pairing d b v) (r : Pairing d c w)
    (s : Pairing w u x) (t : Pairing w v y) (l : Pairing w c z)
    (o : x = -1) (hu : 1 < u) (hz : 1 < z) (hy : 1 < y) :
    1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < v := by
  have w1 := s.pull (by linarith) hu
  have c1 := l.push hz.le w1
  have d1 := r.pull w1.le c1
  have v1 := t.push hy.le w1
  exact ⟨p.push hu.le d1,q.push v1.le d1,c1,v1⟩

theorem center (p : Pairing d a u) (q : Pairing d b v) (r : Pairing d c w)
    (s : Pairing w u x) (t : Pairing w v y) (l : Pairing w c z)
    (o : z = -1) (hc : 1 < c) (hx : 1 < x) (hy : 1 < y) :
    1 < a ∧ 1 < b ∧ 1 < u ∧ 1 < v := by
  have w1 := l.pull (by linarith) hc
  have d1 := r.pull w1.le hc
  have u1 := s.push hx.le w1
  have v1 := t.push hy.le w1
  exact ⟨p.push u1.le d1,q.push v1.le d1,u1,v1⟩

end Pairing

variable (f : Frame) (t : Cuts) (l : Form)

theorem pairing (a b : V3) (p : Depth) :
    Pairing (l.atPt a) (l.atPt b) (l.atPt (mix a b p.val)) :=
  ⟨p,mix_eval _ _ _ _⟩

theorem raw_support (m : Row) (o : l.atPt (f.raw t (.inr m)) = -1)
    (rise : ∀ i, 1 < l.atPt (f.raw t (ray m i))) (k : Knot) (ne : k ≠ .inr m) :
    1 < l.atPt (f.raw t k) := by
  have p := pairing l f.D f.A t.u
  have q := pairing l f.D f.B t.v
  have r := pairing l f.D f.C t.w
  have s := pairing l (f.W t) (f.U t) t.x
  have a := pairing l (f.W t) (f.V t) t.y
  have b := pairing l (f.W t) f.C t.z
  have i := rise 0
  have j := rise 1
  have h := rise 2
  have fields : (m ≠ 0 → 1 < l.atPt (f.X t)) ∧
      (m ≠ 1 → 1 < l.atPt (f.U t)) ∧ (m ≠ 2 → 1 < l.atPt (f.Z t)) ∧
      (m ≠ 3 → 1 < l.atPt (f.V t)) ∧ (m ≠ 4 → 1 < l.atPt (f.Y t)) ∧
      1 < l.atPt f.A ∧ 1 < l.atPt f.B ∧ 1 < l.atPt f.C := by
    rcases (by decide : ∀ m : Row, m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4) m with rfl|rfl|rfl|rfl|rfl
    · obtain ⟨u,v,w,z⟩ := p.wing q r s a b o i j h
      exact ⟨fun n => (n rfl).elim,fun _ => i,fun _ => j,fun _ => z,fun _ => h,u,v,w⟩
    · obtain ⟨u,v,w,z⟩ := p.middle q r s a b o i j h
      exact ⟨fun _ => h,fun n => (n rfl).elim,fun _ => z,fun _ => j,fun _ => w,i,u,v⟩
    · obtain ⟨u,v,w,z⟩ := p.center q r s a b o i j h
      exact ⟨fun _ => j,fun _ => w,fun n => (n rfl).elim,fun _ => z,fun _ => h,u,v,i⟩
    · obtain ⟨u,v,w,z⟩ := q.middle p r a s b o i j h
      exact ⟨fun _ => w,fun _ => j,fun _ => z,fun n => (n rfl).elim,fun _ => h,u,i,v⟩
    obtain ⟨u,v,w,z⟩ := q.wing p r a s b o i j h
    exact ⟨fun _ => h,fun _ => z,fun _ => j,fun _ => i,fun n => (n rfl).elim,v,u,w⟩
  obtain ⟨x,u,z,v,y,aa,bb,cc⟩ := fields
  rcases k with i|i
  · rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact aa
    · exact bb
    exact cc
  have n : m ≠ i := fun e => ne (congrArg Sum.inr e.symm)
  rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i with rfl|rfl|rfl|rfl|rfl
  · exact x n
  · exact u n
  · exact z n
  · exact v n
  exact y n


end VertexDecision.Cap.Patch.Frame

import VertexDecision.TenRows
import VertexDecision.Placement

noncomputable section
namespace VertexDecision.Ten.World
open Flare Branches
open Lock (place)
open Narrow (signX)

structure Pose where
  org : V2
  u : V2
  v : V2
  axes : Slide.Axes u v

namespace Pose

def view (X : Pose) (z : V2) := X.org + place X.u X.v z

def dual (X : Pose) (n : V2) : V2 := (dot2 n X.u, dot2 n X.v)

theorem dual_sq (X : Pose) (z : V2) : sq2 (X.dual z) = sq2 z := by
  simp only [dual,sq2,dot2] at *
  have h := X.axes.square z
  simpa only [sq2,dot2,pow_two] using h

theorem dual_dot (X : Pose) (p q : V2) : dot2 (X.dual p) (X.dual q) = dot2 p q := by
  have h := X.dual_sq (p+q)
  have u := X.dual_sq p
  have v := X.dual_sq q
  simp only [dual,sq2,dot2,Prod.fst_add,Prod.snd_add] at h u v ⊢
  linear_combination (h-u-v)/2

theorem dual_place (X : Pose) (z : V2) : place X.u X.v (X.dual z) = z := by
  rw [show X.dual z = (dot2 X.u z,dot2 X.v z) by
    apply Prod.ext <;> simp [dual,dot2] <;> ring]
  exact Lock.expand X.axes _

theorem dual_ne (X : Pose) {z : V2} (h : z ≠ 0) : X.dual z ≠ 0 := by
  intro eq
  apply h
  have g := X.dual_place z
  simpa [eq,place] using g.symm

theorem height (X : Pose) (n z : V2) :
    dot2 n (X.view z) = dot2 n X.org + dot2 (X.dual n) z := by
  simp [view,dot2,dual,place]
  ring

@[simp] theorem origin (X : Pose) : X.view 0 = X.org := by simp [view,place]

theorem axes_of_basis (X Y : Pose) :
    Slide.Axes (Y.dual X.u) (Y.dual X.v) :=
  ⟨(Y.dual_sq _).trans X.axes.first,(Y.dual_sq _).trans X.axes.second,
    (Y.dual_dot _ _).trans X.axes.perp⟩

theorem orient {u v : V2} (b : Slide.Axes u v) :
    ∃ (a : Turn) (f : Bool), ∀ z : V2, place u v z = a.act (signX f z.1,-z.2) := by
  have g := b.first
  simp only [sq2,dot2] at g
  rcases Lock.signs b with eq|eq
  · refine ⟨⟨-u.1,-u.2,by linarith only [g]⟩,true,?_⟩
    intro z
    rw [eq]
    apply Prod.ext <;> simp [place,Lock.perp,Turn.act,signX] <;> ring
  refine ⟨⟨u.1,u.2,by linarith only [g]⟩,false,?_⟩
  intro z
  rw [eq]
  apply Prod.ext <;> simp [place,Lock.perp,Turn.act,signX] <;> ring

theorem relative (X Y : Pose) (q : V2) (pin : X.view q = Y.view 0) :
    ∃ (a : Turn) (f : Bool), ∀ z, X.view z = Y.view (forward q f a z) := by
  obtain ⟨a,f,h⟩ := orient (axes_of_basis X Y)
  refine ⟨a,f,?_⟩
  intro z
  have g : forward q f a z = place (Y.dual X.u) (Y.dual X.v) (z-q) := by
    rw [h]
    simp [forward,neg_sub]
  have t : place Y.u Y.v (place (Y.dual X.u) (Y.dual X.v) (z-q)) =
      place X.u X.v (z-q) := by
    calc
      _ = place (place Y.u Y.v (Y.dual X.u)) (place Y.u Y.v (Y.dual X.v)) (z-q) := by
        apply Prod.ext <;> simp [place] <;> ring
      _ = _ := by rw [dual_place,dual_place]
  rw [origin] at pin
  rw [g]
  change X.view z = Y.org + _
  rw [← pin,t]
  apply Prod.ext <;> simp [view,place] <;> ring

end Pose
variable {S T U : Set V2} {X Y Z : Pose} {q p : V2} {f g : Bool} {a b : Turn}

def Clear (Y X : Pose) (T S : Set V2) := Halfplanes (Y.view '' T) (X.view '' S)

theorem pull {h : V2 → V2} (change : ∀ z, X.view z = Y.view (h z))
    (sep : Clear Y X T S) :
    ∃ (n : V2) (t : ℝ), n ≠ 0 ∧ (∀ z ∈ T, dot2 n z ≤ t) ∧
      ∀ z ∈ S, t ≤ dot2 n (h z) := by
  obtain ⟨n,t,k,l,r⟩ := sep
  refine ⟨Y.dual n,t-dot2 n Y.org,Y.dual_ne k,?_,?_⟩
  · intro z hz
    have e := l _ ⟨_,hz,rfl⟩
    rw [Y.height] at e
    linarith only [e]
  intro z hz
  have e := r _ ⟨_,hz,rfl⟩
  rw [change,Y.height] at e
  linarith only [e]

def Ray (S : Set V2) (q d : V2) := ∃ t : ℝ, 0 < t ∧ q+t • d ∈ S

structure Rim (S T : Set V2) (q : V2) (u v w : ℝ) : Prop where
  outgoing : q ∈ S
  incoming : 0 ∈ T
  left : Ray T 0 (-1,-u)
  right : Ray T 0 (1,v)
  tail : Ray S q (-1,w)
  head : Ray S q (1,-v)

set_option maxHeartbeats 550000 in
theorem pin {u v w : ℝ} (rim : Rim S T q u v w)
    (change : ∀ z, X.view z = Y.view (forward q f a z))
    (sep : Clear Y X T S) : Pin u v w f a := by
  obtain ⟨n,t,k,l,r⟩ := pull change sep
  have tn : t ≤ 0 := by
    have h := r _ rim.outgoing
    cases f <;> simpa [forward,signX,Turn.act,dot2] using h
  have tp : 0 ≤ t := by simpa [dot2] using l _ rim.incoming
  have low (d : V2) (m : Ray T 0 d) : dot2 n d ≤ 0 := by
    obtain ⟨s,pos,e⟩ := m
    have h := (l _ e).trans tn
    rw [show dot2 n (0 + s • d) = s*dot2 n d by simp [dot2]; ring] at h
    exact nonpos_of_mul_nonpos_right h pos
  have high (d : V2) (m : Ray S q d) : 0 ≤ dot2 n (a.act (signX f d.1,-d.2)) := by
    obtain ⟨s,pos,e⟩ := m
    have h := tp.trans (r _ e)
    rw [show dot2 n (forward q f a (q + s • d)) =
        s*dot2 n (a.act (signX f d.1,-d.2)) by
          cases f <;> simp [dot2,forward,signX,Turn.act] <;> ring] at h
    exact nonneg_of_mul_nonneg_right h pos
  refine ⟨n,k,low (-1,-u) rim.left,low (1,v) rim.right,?_,?_⟩
  · exact high (-1,w) rim.tail
  simpa only [neg_neg] using high (1,-v) rim.head

theorem apart (first : ∀ z, X.view z = Y.view (forward q f a z))
    (second : ∀ z, Y.view z = Z.view (forward p g b z))
    (sep : Clear Z X U S) : Ten.Apart q p a b f g S U :=
  pull (h:=fun z => forward p g b (forward q f a z))
    (fun z => (first z).trans (second _)) sep

structure Pattern (S : ℕ → Set V2) (m : ℕ) (L r : ℝ) : Prop where
  pos : 0 < r
  cap : r ≤ 1/20000
  scale : 574/1000 ≤ L*r
  rims : ∀ i, i ≤ m+2 →
    Rim (S i) (S (i+1)) (anchor r m i)
      (angles r m i).1 (angles r m i).2.1 (angles r m i).2.2
  boxes : ∀ i, i ≤ m+3 → Contains (S i)
  tips : ∀ i, i ≤ m → Narrow.tipCorner ∈ S i
  changed : changedTip ∈ S (m+1)
  ends : ∀ i, i ≤ m → 0 ∈ S (i+2) ∧ Narrow.d ∈ S (i+2) ∧ Narrow.w ∈ S (i+2)
  terminal : 0 ∈ S (m+3) ∧ d0 r ∈ S (m+3) ∧ w0 ∈ S (m+3)

structure Placed (S : ℕ → Set V2) (m : ℕ) (r : ℝ) (P : ℕ → Pose) : Prop where
  joins : ∀ i, i ≤ m+2 → (P i).view (anchor r m i) = (P (i+1)).view 0
  neighbor : ∀ i, i ≤ m+2 → Clear (P (i+1)) (P i) (S (i+1)) (S i)
  skip : ∀ i, i ≤ m+1 → Clear (P (i+2)) (P i) (S (i+2)) (S i)

variable {D : ℕ → Set V2} {P : ℕ → Pose} {m : ℕ} {L r : ℝ}

theorem Placed.read (h : Placed D m r P) (pat : Pattern D m L r) :
    ∃ a, FreeRow a (fun _ => false) D m L r ∧
      ∀ i, i ≤ m+2 → ∀ z, (P i).view z =
        (P (i+1)).view (forward (anchor r m i) false (a i) z) := by
  have e (i : ℕ) : ∃ (u : Turn) (v : Bool), i ≤ m+2 → ∀ z,
      (P i).view z = (P (i+1)).view (forward (anchor r m i) v u z) := by
    by_cases k : i ≤ m+2
    · obtain ⟨u,v,t⟩ := Pose.relative _ _ _ (h.joins i k)
      exact ⟨u,v,fun _ => t⟩
    exact ⟨⟨1,0,by norm_num⟩,false,fun j => (k j).elim⟩
  choose a f w using e
  have row : FreeRow a f D m L r := by
    refine ⟨pat.pos,pat.cap,pat.scale,?_,pat.boxes,pat.tips,pat.changed,pat.ends,pat.terminal,?_⟩
    · exact fun i hi => pin (pat.rims i hi) (w i hi) (h.neighbor i hi)
    intro i hi
    exact apart (w i (by omega)) (w (i+1) (by omega)) (h.skip i hi)
  refine ⟨a,?_,?_⟩
  · refine ⟨pat.pos,pat.cap,pat.scale,?_,pat.boxes,pat.tips,pat.changed,pat.ends,pat.terminal,?_⟩
    · intro i hi
      rw [← row.direct i hi]
      exact row.pins i hi
    intro i hi
    simpa only [row.direct i (by omega),row.direct (i+1) (by omega)] using row.apart i hi
  intro i hi
  simpa only [row.direct i hi] using w i hi

end VertexDecision.Ten.World

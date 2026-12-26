import VertexDecision.UniversalReadPaper
import VertexDecision.JointSystem
import VertexDecision.Connector

noncomputable section
namespace VertexDecision.Ten.World
open Flare Branches Cap
open Narrow (signX)

def mirror (f : Bool) (z : V2) : V2 := (signX f z.1,z.2)

def coord (z : V2) (i : Bool) : ℝ := if i then z.2 else z.1

def matrix (X : Pose) : Table ℝ := fun i j => coord (if j then X.v else X.u) i

variable {X Y Z : Pose} {f j : Bool} {t : Turn} {L r q D u h : ℝ} {S T : Set V2}

theorem matrix_unit (X : Pose) (i : Bool) :
    (matrix X i false)^2 + (matrix X i true)^2 = 1 := by
  cases i
  · simpa [matrix,coord,dot2,sq2] using X.axes.square (1,0)
  simpa [matrix,coord,dot2,sq2] using X.axes.square (0,1)

def Relative (X Y : Pose) (f : Bool) (t : Turn) :=
  ∀ z, Y.view z = X.view (t.act (mirror f z))

theorem aligned (e : Y.view 0 = X.view 0) : ∃ f t, Relative X Y f t := by
  obtain ⟨a,b,k⟩ := Y.relative X 0 e
  refine ⟨!b,⟨-a.c,-a.s,by simp [a.unit]⟩,?_⟩
  intro z
  rw [k]
  congr 1
  cases b <;> apply Prod.ext <;> simp [forward,Turn.act,mirror,signX]

theorem Relative.mat (h : Relative X Y f t) : matrix Y = rotate (matrix X) f t := by
  have e : Y.org = X.org := by
    have z := h 0
    simpa [Pose.view,Lock.place,Turn.act,mirror,signX] using z
  have a := h (1,0)
  have b := h (0,1)
  funext i j
  cases f <;> cases i <;> cases j <;>
    simp [Pose.view,Lock.place,Turn.act,mirror,signX,matrix,coord,rotate,e,Prod.ext_iff] at a b ⊢
  all_goals obtain ⟨x,y⟩ := a; obtain ⟨w,z⟩ := b; linarith

structure Mouth (S T : Set V2) (L : ℝ) : Prop where
  lower : ∃ p q : ℝ, 0 < p ∧ p ≤ 2 ∧ 0 < q ∧ q ≤ 2 ∧
    ((-2*L,-p) : V2) ∈ S ∧ ((L,-q) : V2) ∈ S
  upper : ((-L,11/20) : V2) ∈ T ∧ ((L,11/20) : V2) ∈ T
  base : 0 ∈ S
  apex : 0 ∈ T

theorem Relative.main (h : Relative X Y f t) (m : Mouth S T L)
    (sep : Clear X Y S T) : MainPin L t := by
  obtain ⟨n,c,k,l,r⟩ := pull (h:=fun z => t.act (mirror f z)) h sep
  obtain ⟨p,q,a,b,d,e,s,u⟩ := m.lower
  have cp : 0 ≤ c := by simpa [dot2] using l _ m.base
  have cn : c ≤ 0 := by cases f <;> simpa [mirror,Turn.act,signX,dot2] using r _ m.apex
  refine ⟨p,q,n,a,b,d,e,k,(l _ s).trans cn,(l _ u).trans cn,?_⟩
  have v := cp.trans (r _ m.upper.1)
  have w := cp.trans (r _ m.upper.2)
  cases f
  · exact ⟨v,w⟩
  simp [mirror,signX] at v w
  exact ⟨w,v⟩

structure Test (T : Set V2) (j : Bool) (L D u h : ℝ) : Prop where
  left : mirror j (flank u h (-D-L/8)) ∈ T
  right : mirror j (flank u h (-D+L/8)) ∈ T
  top : ((0,2*L) : V2) ∈ T

def side (j : Bool) (t : Turn) : ℝ := if j then -t.s else t.s

theorem Relative.invert (a : Relative X Y f t) (j : Bool) (w : V2) :
    X.view (mirror j w) =
      Y.view (mirror (xor f j) (localPoint t.c (side j t) w)) := by
  rw [a]
  congr 1
  cases f <;> cases j <;> apply Prod.ext <;>
    simp [side,mirror,signX,localPoint,Turn.act]
  all_goals first | linear_combination -w.1*t.unit | linear_combination w.1*t.unit |
    linear_combination -w.2*t.unit

theorem Relative.outside (a : Relative X Y f t)
    (test : Test T (xor f j) L D u h)
    (sep : Clear Y Z T S) {w z : V2} (hz : z ∈ S)
    (eq : Z.view z = X.view (mirror j w)) :
    Outside L D u h (localPoint t.c (side j t) w) := by
  obtain ⟨n,c,nz,l,r⟩ := sep
  have g := r _ ⟨_,hz,rfl⟩
  rw [eq,a.invert,Y.height] at g
  let q := Y.dual n
  have hm (p : V2) : dot2 (mirror (xor f j) q) p = dot2 q (mirror (xor f j) p) := by
    cases f <;> cases j <;> simp [dot2,mirror,signX]
  have low (p : V2) (hp : mirror (xor f j) p ∈ T) :
      dot2 (mirror (xor f j) q) p ≤ dot2 (mirror (xor f j) q)
        (localPoint t.c (side j t) w) := by
    have b := l _ ⟨_,hp,rfl⟩
    rw [Y.height] at b
    rw [hm,hm]
    exact le_of_add_le_add_left (b.trans g)
  have nz' : mirror (xor f j) q ≠ 0 := by
    have z := Y.dual_ne nz
    change q ≠ 0 at z
    cases f <;> cases j <;> simpa [mirror,signX,Prod.ext_iff] using z
  refine ⟨_,nz',low _ test.left,low _ test.right,low _ ?_⟩
  simpa [mirror,signX] using test.top

def chart (j : Bool) (D r : ℝ) (z : V2) :=
  mirror j (((-D,-D*r) : V2) + z)

variable {U K R : Type} {A : Pins U K R} {C g : R → V2} {k : ℝ}

def Same (low term : Plate A C k) (j : Bool) (D r : ℝ) :=
  ∀ z ∈ term.corners, chart j D r z ∈ low.corners ∧
    term.loc z = low.loc (chart j D r z)

private theorem scalar {a b n : V2} (d : Lock.det a b ≠ 0)
    (l : dot2 n a = 0) (r : dot2 n b = 0) (z : V2) : dot2 n z = 0 := by
  have e : Lock.det a b * dot2 n z = 0 := by
    unfold dot2 at l r
    unfold Lock.det dot2
    linear_combination (b.2*z.1-b.1*z.2)*l+(a.1*z.2-a.2*z.1)*r
  exact (mul_eq_zero.mp e).resolve_left d

private theorem swing (j : Bool) (n y : V2) :
    dot2 (mirror j n) y = dot2 n (mirror j y) := by
  cases j <;> simp [dot2,mirror,signX]

theorem Same.align {low term : Plate A C k} (p : Same low term j D r)
    (l : low.Fits g X) (v : term.Fits g Y) (z : V2) :
    Y.view z = X.view (chart j D r z) := by
  have eq (y : V2) (hy : y ∈ term.corners) : Y.view y = X.view (chart j D r y) := by
    rw [v _ hy,l _ (p _ hy).1,(p _ hy).2]
  have test (n : V2) : dot2 n (Y.view z) = dot2 n (X.view (chart j D r z)) := by
    let w := Y.dual n - mirror j (X.dual n)
    have E (y : V2) : dot2 n (Y.view y) - dot2 n (X.view (chart j D r y)) =
        dot2 w y := by
      have e := congrArg (dot2 n) (eq 0 term.origin)
      rw [Y.height,X.height,chart,← swing] at e
      rw [Y.height,X.height,chart,← swing]
      simp only [w,dot2,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
        Prod.fst_zero,Prod.snd_zero] at e ⊢
      linarith only [e]
    have hz (y : V2) (hy : y ∈ term.corners) : dot2 w y = 0 := by
      rw [← E,eq y hy,sub_self]
    obtain ⟨a,ha,b,hb,d⟩ := term.axis
    exact sub_eq_zero.mp ((E z).trans (scalar d (hz _ ha) (hz _ hb) z))
  exact Prod.ext (by simpa [dot2] using test (1,0)) (by simpa [dot2] using test (0,1))

def stop : V2 := (1,-12/5)

theorem last_corner {low term : Plate A C k} {m : ℕ} {a : Turn}
    (p : Same low term j D r) (l : low.Fits g X) (v : term.Fits g Y)
    (e : ∀ z, Z.view z = Y.view (forward (anchor r m (m+2)) false a z))
    (design : (D+2)*u+h = 12/5-(D+2)*r) :
    Z.view stop = X.view (mirror j (corner D u h r a)) := by
  rw [e,p.align l v,chart,corner]
  congr 2
  apply Prod.ext <;> norm_num [stop,forward,anchor,Turn.act,signX]
  · ring_nf
    simp
  linarith only [design]

end VertexDecision.Ten.World

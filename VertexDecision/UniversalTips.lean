import VertexDecision.UniversalProbe

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build Lock Lock.Plate
open Slide (Near Tips)

variable {F : Type} {D : Board F} {M : F → Motion} {s d : ℝ} {a b : F} {o : V2}

def second (o : V2) (s : ℝ) := o + ((0,-2*s^2) : V2)

def riseTip (D : Board F) (d s : ℝ) (a b : F) (o : V2) :=
  ∃ i j, i ≠ j ∧
    On D d a i o (o+((1/2,s/2) : V2)) (o+((-1/2,s/2) : V2)) ∧
    On D d b j (second o s) (second o s+((1/2,-s/2) : V2))
      (second o s+((-1/2,-s/2) : V2))

def gap (M : F → Motion) (a b : F) (o : V2) (s : ℝ) :=
  (M b).go (second o s) - (M a).go o

theorem riseTip.read (t : riseTip D d s a b o) (h : Study D d M)
    (f : VertexDecision.Array.Parallel (M a).go) :
    Tips s (gap M a b o s) (M b).u (M b).v := by
  obtain ⟨i,j,ne,A,B⟩ := t
  let c := (M a).go o
  obtain ⟨w,l,r,k⟩ := A.read h c
  obtain ⟨p,x,y,m⟩ := B.read h c
  have e (z : V2) : (M a).go (o+z)-c = z := by unfold c; rw [f,f]; abel
  rw [e] at l r
  rw [show (M a).go o - c = 0 from sub_self _] at w
  refine ⟨_,_,split (h.separate (Ne.symm ne) c) m k,subset_convexHull ℝ _ p,
    subset_convexHull ℝ _ w,?_,?_,subset_convexHull ℝ _ l,subset_convexHull ℝ _ r⟩
  · convert subset_convexHull ℝ _ x using 1
    apply Prod.ext <;> simp [gap,c,Motion.go,world,place] <;> ring
  · convert subset_convexHull ℝ _ y using 1
    apply Prod.ext <;> simp [gap,c,Motion.go,world,place] <;> ring

def hub (s : ℝ) : V2 := (8,-s^2)

def key (D : Board F) (d s : ℝ) (a b : F) (o : V2) :=
  ∃ i j x y, i ≠ j ∧
    On D d a i (o+(hub s+((-1/20,-1/20) : V2))) (o+(hub s+((1/20,-1/20) : V2)))
      (o+(hub s+((0,1/20) : V2))) ∧
    On D d b j (second o s+((-8,s^2) : V2)) x y

theorem key.box {A : Set V2} {p q : V2} (c : Convex ℝ A)
    (x : p+((-1/20,-1/20) : V2) ∈ A) (y : p+((1/20,-1/20) : V2) ∈ A)
    (z : p+((0,1/20) : V2) ∈ A) (small : Near (1/400) (q-p)) : q ∈ interior A := by
  have i := abs_le.mp small.1
  have j := abs_le.mp small.2
  simp only [Prod.fst_sub,Prod.snd_sub] at i j
  refine OpenTriangle.mem_interior c x y z ?_
    ⟨1/4+10*(q.1-p.1)-5*(q.2-p.2),1/2+10*(q.2-p.2),
      by linarith,by linarith,by linarith,?_⟩
  · norm_num [Plane.det]
  apply Prod.ext <;> simp <;> ring

theorem key.read (k : key D d s a b o) (h : Study D d M)
    (f : VertexDecision.Array.Parallel (M a).go) (hs : 0 < s) (sm : s ≤ 1/10000)
    (t : riseTip D d s a b o) {v : V2} (e : sq2 v = 2*s^4)
    (g : sq2 (gap M a b o s-v) = 2*s^4) :
    Slide.Tether s (gap M a b o s) (M b).u (M b).v := by
  obtain ⟨i,j,x,y,ne,A,B⟩ := k
  let c := (M a).go o
  obtain ⟨w,l,r,m⟩ := A.read h c
  obtain ⟨p,_,_,n⟩ := B.read h c
  have tr (z : V2) : (M a).go (o+z)-c = z := by unfold c; rw [f,f]; abel
  rw [tr] at w l r
  apply tether hs sm (t.read h f) (M b).basis e g (split (h.separate ne c) m n)
  · intro q tiny
    exact box (convex_convexHull _ _) (subset_convexHull ℝ _ w)
      (subset_convexHull ℝ _ l) (subset_convexHull ℝ _ r) tiny
  convert subset_convexHull ℝ _ p using 1
  apply Prod.ext <;> simp [gap,c,Motion.go,world,place] <;> ring

end VertexDecision.Universal

import VertexDecision.Front

noncomputable section
namespace VertexDecision.Array
open Flare Slide

variable {a b : V2} {s k : ℝ}

def trans (a : V2) : Pose := fun z => z+a

def bodies (p : Map) : Bodies := fun i j => trans (p i j)

theorem shifts_bodies (p : Map) : shifts (bodies p) = p := by
  funext i j; simp [shifts,shift,bodies,trans]

theorem vpair (dx : a.1 = b.1) : Tie N E a b := by
  refine ⟨0,0,constructFront (n := E) ?_ ?_ ?_ ?_ ?_,
    constructFront (n := -E) ?_ ?_ ?_ ?_ ?_⟩ <;>
    norm_num [E,N,dot2,Plane.det,dx]

theorem diagpair (d : proj a = proj b) : Tie (E+N) N a b := by
  unfold proj at d
  refine ⟨0,0,constructFront (n := (-1,1)) ?_ ?_ ?_ ?_ ?_,
    constructFront (n := (1,-1)) ?_ ?_ ?_ ?_ ?_⟩ <;>
    norm_num [E,N,dot2,Plane.det] <;> linarith

theorem bound_pair {x t : ℝ} (dx : |x-t| ≤ 1/20) :
    (t ≤ x → lowerStop t x) ∧ (x ≤ t → upperStop t x) := by
  constructor
  · intro h
    refine ⟨0,(x-t,0),constructFront (n := E) ?_ ?_ ?_ ?_ ?_,?_,?_⟩ <;>
      norm_num [Near,E,N,dot2,Plane.det,dx]; linarith
  · intro h
    refine ⟨0,(x-t,0),constructFront (n := -E) ?_ ?_ ?_ ?_ ?_,?_,?_⟩ <;>
      norm_num [Near,E,N,dot2,Plane.det,dx]; linarith

def foot (s : ℝ) (a b : V2) : V2 := (b.1-a.1,b.2-a.2-2*s^2)

theorem shift_foot (z : V2) : move s (foot s a b) E N z = z+(b-a) := by
  ext <;> simp [move,foot,E,N] <;> ring

theorem lift_tether {T W : V2} (hs : 0 < s) (tiny : s ≤ 1/10000)
    (near : Near (s^2/100) (b-a))
    (along : Plane.det T W ≠ 0) (box : Near 1 T)
    (ortho : ∃ n : V2, n ≠ 0 ∧ dot2 n T = 0 ∧ 0 ≤ dot2 n W ∧ dot2 n (b-a) = 0) :
    tether s T W (trans a) (trans b) := by
  obtain ⟨n,nz,nt,nw,nb⟩ := ortho
  have h : Tether s (foot s a b) E N :=
    standard hs tiny near.1 (by simpa [foot] using near.2)
  have front (p : V2) : Front p T W (move s (foot s a b) E N p) := by
    rw [shift_foot]
    apply constructFront nz along nt nw
    simp only [dot2,Prod.fst_add,Prod.snd_add] at nb ⊢
    linarith
  have back : Front 0 T (-W) (move s (foot s a b) E N 0) := by
    rw [shift_foot]
    apply constructFront (n := -n) (neg_ne_zero.mpr nz)
    · simp [Plane.det] at along ⊢; intro e; apply along; linarith
    · simp [dot2] at nt ⊢; linarith
    · simp [dot2] at nw ⊢; linarith
    · simp [dot2] at nb ⊢; linarith
  refine ⟨foot s a b,E,N,0,0,1,1,h,?_,?_⟩
  · refine ⟨by norm_num,by linarith,?_,by norm_num [Near],?_,front _,back,front _⟩ <;>
      simpa [Near] using box
  · intro z
    rw [shift_foot]
    unfold trans
    abel

theorem h_tether (hs : 0 < s) (tiny : s ≤ 1/10000)
    (near : Near (s^2/100) (b-a)) (eq : b.2 = a.2) :
    tether s E N (trans a) (trans b) :=
  lift_tether hs tiny near (by norm_num [Plane.det,E,N]) (by norm_num [Near,E])
    ⟨N,by simp [N],by norm_num [dot2,E,N],by norm_num [dot2,N],by simp [N,dot2,eq]⟩

theorem v_tether (hs : 0 < s) (tiny : s ≤ 1/10000)
    (near : Near (s^2/100) (b-a)) (eq : b.1 = a.1) :
    tether s N E (trans a) (trans b) :=
  lift_tether hs tiny near (by norm_num [Plane.det,E,N]) (by norm_num [Near,N])
    ⟨E,by simp [E],by norm_num [dot2,E,N],by norm_num [dot2,E],by simp [E,dot2,eq]⟩

variable {m n : ℕ} {p : Map}

structure Scale (s k : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1/10000
  tiny : k ≤ 1/100000000
  positive : 0 < k
  drift : 5*s^2 ≤ 1/10000000
  fit : 4*k ≤ s^2/100

namespace Scale

theorem fourth {s : ℝ} (pos : 0 < s) (sm : s ≤ 1/10000) : Scale s (s^4) := by
  have e := pow_le_pow_left₀ pos.le sm 2
  have t := pow_le_pow_left₀ pos.le sm 4
  refine ⟨pos,sm,by norm_num at t; linarith,by positivity,by nlinarith,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg s)]

variable (r : Scale s k) (h : Local p m k)
include r h

theorem frame (sl : Slides p m) : Frame s (bodies p) m := by
  refine ⟨r.drift,⟨?_,?_,?_⟩,?_⟩
  · intro z
    simp [shift,bodies,trans]
  · intro j b
    have eq := sl.1 _ (Nat.zero_le _) j b
    refine v_tether r.pos r.small ⟨?_,(h j b).2.trans r.fit⟩ eq
    simp only [Prod.fst_sub,eq,sub_self,abs_zero]
    positivity
  · intro i a j b
    have eq := sl.2 i a j b
    refine h_tether r.pos r.small ⟨?_,?_⟩ eq
    · rw [Prod.fst_sub,sl.x _ _ a b,sl.x _ _ a.le b]
      exact (h i a).1.trans r.fit
    · simp only [Prod.snd_sub,eq,sub_self,abs_zero]
      positivity
  · intro i a j b _
    unfold vertPair
    rw [shifts_bodies]
    exact .inl (vpair (sl.1 i a j b).symm)

theorem cross (sl : Slides p m) {i j : ℕ} (a : i+1 < m) (b : j < m)
    (cp : across p i j) : crossing s (bodies p) i j := by
  obtain ⟨w,x,y,d,e⟩ := cp
  have h1 : i < m := by omega
  have bound : Near (s^2/100) (w-p (i+1) j) := by
    have eq : w.2-(p (i+1) j).2 = xx p i := by
      unfold xx
      unfold proj at d
      rw [← sl.x _ _ h1 b.le, ← sl.x _ _ h1.le b.le]
      linarith [sl.2 i h1 j b.le]
    refine ⟨?_,?_⟩
    · simp only [Prod.fst_sub,x,sub_self,abs_zero]
      positivity
    · rw [Prod.snd_sub,eq]
      exact (h i h1).1.trans r.fit
  unfold crossing
  rw [shifts_bodies]
  refine ⟨trans w,v_tether r.pos r.small bound x.symm,?_⟩
  rw [show shift (trans w) = w by simp [shift,trans]]
  exact ⟨vpair y,diagpair d,diagpair e⟩

end Scale

theorem slant_of_diag {i j : ℕ} (h : diag p i j) : slant (bodies p) i j := by
  unfold slant
  rw [shifts_bodies]
  exact diagpair h

theorem populate (r : Scale s k) (h : Local p (n+3*m) k) (sl : Slides p (n+3*m))
    (j : Fin m) (q : Equation (Fin n)) (w : q.stations p k j) :
    q.sensors (bodies p) s k j := by
  have h0 : n+3*j.val < n+3*m := by omega
  have h1 : n+3*j.val+1 < n+3*m := by omega
  have h2 : n+3*j.val+2 < n+3*m := by omega
  cases q with
  | one i =>
    change xx p i.val = k at w
    change fixedStop k (xx (shifts (bodies p)) i.val)
    rw [shifts_bodies,w]
    have a := bound_pair (x := k) (t := k) (by norm_num)
    exact ⟨a.1 le_rfl,a.2 le_rfl⟩
  | add i l z =>
    obtain ⟨a,b,c,d⟩ := w
    exact ⟨slant_of_diag a,slant_of_diag b,slant_of_diag c,r.cross h sl h1 h0 d⟩
  | inv i l =>
    obtain ⟨a,b,c,d,e,f⟩ := w
    refine ⟨slant_of_diag a,slant_of_diag b,r.cross h sl h1 h0 c,slant_of_diag d,
      r.cross h sl h2 h1 e,?_⟩
    rw [shifts_bodies]
    exact f

def Passed (eqs : Fin m → Equation (Fin n)) (s k : ℝ) (F : Bodies) :=
  Frame s F (n+3*m) ∧
  (∀ i : Fin n, lowerStop (k/2) (xx (shifts F) i.val) ∧
    upperStop (2*k) (xx (shifts F) i.val) ∧ slant F i.val i.val) ∧
  ∀ j, (eqs j).sensors F s k j

theorem sensors_iff (eqs : Fin m → Equation (Fin n)) (r : Scale s k) :
    Satisfiable eqs ↔ ∃ F, Passed eqs s k F := by
  constructor
  · intro sat
    obtain ⟨p,⟨sl,lim,_,tests⟩,h,_⟩ := realize r.positive r.tiny sat
    refine ⟨bodies p,r.frame h sl,?_,fun j => populate r h sl j _ (tests j)⟩
    intro i
    rw [shifts_bodies]
    obtain ⟨a,b,d⟩ := lim i
    refine ⟨(bound_pair ?_).1 a,(bound_pair ?_).2 b,slant_of_diag d⟩ <;>
      rw [abs_le] <;> constructor <;> linarith [r.tiny,r.positive]
  · rintro ⟨F,fr,b,all⟩
    exact sensors_sound eqs r.positive r.tiny fr b all

theorem fixed_scale (s : ℝ) (pos : 0 < s) (small : s ≤ 1/10000) (eqs : Fin m → Equation (Fin n)) :
    Satisfiable eqs ↔ ∃ F, Passed eqs s (s^4) F :=
  sensors_iff _ (Scale.fourth pos small)

end VertexDecision.Array

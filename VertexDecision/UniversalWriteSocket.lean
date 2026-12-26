import VertexDecision.UniversalWriteMove
import VertexDecision.SocketFit

noncomputable section
namespace VertexDecision.UniversalWrite
open Flare Lock Lock.Plate

structure Spread (A B : Set V2) (v w : V2) : Prop where
  line : ∃ n : V2, ∃ r : ℝ, dot2 n v < dot2 n w ∧
    (∀ x ∈ A, dot2 n x ≤ r) ∧ ∀ x ∈ B, r ≤ dot2 n x

namespace Spread
variable {A B : Set V2} {v w : V2}

theorem swap (h : Spread A B v w) : Spread B A w v := by
  obtain ⟨n,r,m,l,u⟩ := h.line
  have neg (x : V2) : dot2 (-n) x = -dot2 n x := by simp [dot2]; ring
  exact ⟨-n,-r,by rw [neg,neg]; exact neg_lt_neg m,
    fun x k => by rw [neg]; exact neg_le_neg (u x k),
    fun x k => by rw [neg]; exact neg_le_neg (l x k)⟩

theorem offset (h : Spread A B v w) (q : V2) :
    Spread ((fun x => q + x) '' A) ((fun x => q + x) '' B) v w := by
  obtain ⟨n,r,m,l,u⟩ := h.line
  have add (x : V2) : dot2 n (q+x) = dot2 n q + dot2 n x := by simp [dot2]; ring
  refine ⟨n,dot2 n q + r,m,?_,?_⟩
  · rintro _ ⟨x,k,rfl⟩
    rw [add]
    exact add_le_add le_rfl (l x k)
  rintro _ ⟨x,k,rfl⟩
  rw [add]
  exact add_le_add le_rfl (u x k)

theorem pair {F V : Type} {u : F → V → Prop} {z : F → V → V2}
    {s : F → Stage} {i j : F} (h : Spread A B v w)
    (a : Stage.Speed (s i) v) (b : Stage.Speed (s j) w)
    (l : ∀ x, u i x → z i x ∈ A) (r : ∀ x, u j x → z j x ∈ B) :
    RetreatPair u z s i j := by
  obtain ⟨n,t,m,d,e⟩ := h.line
  exact ⟨v,w,n,t,a,b,m,fun x hx => d _ (l x hx),fun x hx => e _ (r x hx)⟩

theorem comparison {s h m : ℝ} {p q : V2}
    (pos : 0 < s) (sm : s ≤ 1/10000) (axes : Slide.Axes v w)
    (rise : |h| ≤ 1/10) (skew : |m| ≤ 1)
    (gap : dot2 (w-m • v) p ≤ dot2 (w-m • v) q) :
    Spread (testFace s p v w 0 m) (testFace s q (-v) (-w) h m) 0 w := by
  obtain ⟨i,j,k⟩ := axes
  have tangent : dot2 (w-m • v) v = -m := by
    simp [dot2,sq2] at i k ⊢
    linear_combination k - m*i
  have normal : dot2 (w-m • v) w = 1 := by
    simp [dot2,sq2] at j k ⊢
    linear_combination j - m*k
  refine ⟨w-m • v,dot2 (w-m • v) p,by rw [normal]; simp [dot2],
    fun _ hx => test_support pos sm (by norm_num) skew tangent normal hx,?_⟩
  intro z hz
  have bound := test_support (n := -(w-m • v)) pos sm rise skew
    (by simp [dot2] at tangent ⊢; linarith) (by simp [dot2] at normal ⊢; linarith) hz
  exact gap.trans (by simp [dot2] at bound ⊢; linarith)

theorem cone {s : ℝ} {p : V2} {u : Bool} {c : ℝ}
    (pos : 0 < s) (sm : s ≤ 1/10000) (f : Bool) (test : c = ratio u ∨ c = -(2/5))
    (safe : ∀ z ∈ A, |z.1-p.1| ≤ c*(z.2-p.2)) :
    Spread A (jaw s p u f) 0 (hand f,0) := by
  refine ⟨(hand f,-c),dot2 (hand f,-c) p,?_,?_,?_⟩
  · cases f <;> norm_num [hand,dot2]
  · intro z hz
    obtain ⟨l,r⟩ := abs_le.mp (safe z hz)
    cases f <;> simp [hand,dot2] <;> linarith
  intro z hz
  have H := (jaw_limits pos sm hz).1
  simp only [dot2]
  rcases test with rfl|rfl
  · linarith [H.2.1]
  linarith [H.2.2]

theorem between {s x : ℝ} (pos : 0 < s) (sm : s ≤ 1/10000) (p : V2) (u : Bool)
    (vel : x < 1) : Spread (jaw s p u true) (jaw s p u false) (x,0) (1,0) := by
  refine ⟨(1,0),p.1,by simpa [dot2] using vel,?_,?_⟩
  · intro z hz
    have h := (jaw_limits pos sm hz).1.1
    simp [hand] at h
    simp [dot2]
    linarith
  intro z hz
  have h := (jaw_limits pos sm hz).1.1
  simp [hand] at h
  simp [dot2]
  linarith

end Spread

variable {s h t : ℝ} {d : V2}

structure SocketMotion (s h t : ℝ) (d : V2) : Prop where
  basePair : Spread (jaw s 0 false true) (jaw s 0 false false) 0 (1,0)
  tipPair : Spread (jaw s d true true) (jaw s d true false) (-1,0) (1,0)
  lower : Spread (rectangle h d) (jaw s 0 false false) 0 (1,0)
  upper : ∀ f, Spread (rectangle h d) (jaw s d true f) 0 (hand f,0)
  cap : ∀ f, Spread (triangleEnd t d) (jaw s d true f) 0 (hand f,0)

theorem retract_socket (pos : 0 < s) (sm : s ≤ 1/10000)
    (hp : 0 < h) (hs : h ≤ 1/10^16) (tp : 0 < t) (ts : t ≤ 1/100)
    (dx : |d.1| ≤ 1/10000000) (lo : 99 ≤ d.2) (hi : d.2 ≤ 101) :
    SocketMotion s h t d := by
  have keep (z : V2) (hz : z ∈ rectangle h d) := plank_limits hp hs dx lo hi hz
  refine ⟨Spread.between (x:=0) pos sm 0 false zero_lt_one,
    Spread.between pos sm _ _ (by norm_num),?_,?_,?_⟩
  · exact Spread.cone pos sm false (.inl rfl) fun z hz => by simpa using (keep z hz).1
  · intro f
    exact Spread.cone pos sm f (.inr rfl) fun z hz => (keep z hz).2
  intro f
  exact Spread.cone pos sm f (.inl rfl) fun z hz => (hat_limits tp ts hz).1

theorem socket_of_test {x y k : ℝ} (pos : 0 < s) (sm : s ≤ 1/10000)
    (hx : |x| ≤ 1/10000000) (hy : |y| ≤ 1/10000) (hk : |k| ≤ 1/1000)
    (test : Socket.Test x y k) :
    let d := hub x y
    Probe s ((delta s)^2) (delta s) k x y (footpath d) (hat d) ∧
    SocketMotion s ((delta s)^2) (delta s) d := by
  intro d
  obtain ⟨hp,hs,tp,ts⟩ := rounding pos sm
  refine ⟨place_probe pos sm hp hs tp ts hx hy ((Socket.test_iff hx hy hk).mp test),
    retract_socket pos sm hp hs tp ts hx ?_ ?_⟩
  · unfold d hub; linarith [(abs_le.mp hy).1]
  unfold d hub; linarith [(abs_le.mp hy).2]

end VertexDecision.UniversalWrite

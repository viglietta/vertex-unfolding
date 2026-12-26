import VertexDecision.TenPins

noncomputable section
namespace VertexDecision.Ten
open Flare Branches
open Narrow (box signX probe)
open WeakPrecision (cos_le)

def anchor (r : ℝ) (n i : ℕ) : V2 :=
  if i = n+2 then (3,-2*r)
  else if i = n+1 then (18749/6250,1/100)
  else (3,3/500)

def Base (q : V2) : Prop :=
  2999/1000 ≤ q.1 ∧ q.1 ≤ 3 ∧ -(1/1000) ≤ q.2 ∧ q.2 ≤ 1/100

theorem anchor_base {r : ℝ} (pr : 0 < r) (ur : r ≤ 1/20000) (n i : ℕ) :
    Base (anchor r n i) := by
  unfold Base anchor
  split_ifs <;> norm_num
  constructor <;> linarith only [pr,ur]

def forward (q : V2) (f : Bool) (a : Turn) (z : V2) : V2 :=
  a.act (signX f (z.1-q.1),q.2-z.2)

def inverse (q : V2) (f : Bool) (a : Turn) (z : V2) : V2 :=
  (q.1+signX f (a.c*z.1+a.s*z.2),q.2+a.s*z.1-a.c*z.2)

theorem forward_inverse (q : V2) (f : Bool) (a : Turn) (z : V2) :
    forward q f a (inverse q f a z) = z := by
  cases f <;> apply Prod.ext <;> simp [forward,inverse,signX,Turn.act]
  all_goals first | linear_combination z.1*a.unit | linear_combination z.2*a.unit

theorem inverse_probe {q : V2} {a : Turn} (h : Base q) (u : Close a) (f : Bool) :
    box (inverse q f a (probe f)) := by
  obtain ⟨k,l,m,t⟩ := h
  obtain ⟨c,s,z⟩ := u
  cases f <;> simp [probe,inverse,signX,box]
  all_goals repeat' first | constructor | linarith only [k,l,m,t,c,s,z,cos_le a]

private theorem box_turn {a : Turn} {x y : ℝ} (h : Close a)
    (xl : -251/1000 ≤ x) (xh : x ≤ 2751/1000)
    (yl : -301/1000 ≤ y) (yh : y ≤ -29/100) :
    box (a.act (x,y)) := by
  have xx : |x| ≤ 3 := abs_le.mpr ⟨by linarith only [xl],by linarith only [xh]⟩
  have yy : |y| ≤ 31/100 := abs_le.mpr ⟨by linarith only [yl],by linarith only [yh]⟩
  have ss : |a.s| ≤ 1/20 := abs_le.mpr ⟨h.2.1,h.2.2⟩
  have cc : |a.c-1| ≤ 1/500 := abs_le.mpr
    ⟨by linarith only [h.1],by linarith only [cos_le a]⟩
  have mult {u v x y : ℝ} (ex : |x| ≤ u) (ey : |y| ≤ v) :
      -(u*v) ≤ x*y ∧ x*y ≤ u*v := by
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_mul ex ey (abs_nonneg _) ((abs_nonneg _).trans ex)
  have p := mult cc xx
  have q := mult ss yy
  have r := mult ss xx
  have s := mult cc yy
  simp only [box,Turn.act]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [xl,xh,yl,yh,p.1,p.2,q.1,q.2,r.1,r.2,s.1,s.2]

theorem forward_probe {q : V2} {b : Turn} {f g : Bool} (h : Base q)
    (u : Close b) (bad : f = true ∨ g = true) :
    box (forward q g b (probe f)) := by
  obtain ⟨k,l,m,t⟩ := h
  apply box_turn u <;> cases f <;> cases g <;>
    simp [probe,signX] at bad ⊢ <;> linarith only [k,l,m,t]

def Contains (S : Set V2) : Prop :=
  ∀ x y : ℝ, -1/2 ≤ x → x ≤ 7/2 → -48/100 ≤ y → y ≤ -1/10 → (x,y) ∈ S

theorem member {S : Set V2} {z : V2} (h : Contains S) (b : box z) : z ∈ S :=
  h z.1 z.2 b.1.le b.2.1.le b.2.2.1.le b.2.2.2.le

theorem strict_support {S : Set V2} {z n : V2} {t : ℝ}
    (h : Contains S) (b : box z) (nz : n ≠ 0)
    (bound : ∀ v ∈ S, dot2 n v ≤ t) : dot2 n z < t := by
  obtain ⟨x,y,u,v⟩ := b
  by_contra! neg
  have l := bound _ (h _ _ le_rfl (by norm_num) u.le v.le)
  have r := bound _ (h _ _ (by norm_num) le_rfl u.le v.le)
  have m := bound _ (h _ _ x.le y.le le_rfl (by norm_num))
  have k := bound _ (h _ _ x.le y.le (by norm_num) le_rfl)
  simp only [dot2] at neg l r m k
  apply nz
  apply Prod.ext
  · change n.1 = 0
    rcases lt_trichotomy n.1 0 with a|a|a
    · linarith only [neg,l,mul_lt_mul_of_neg_left x a]
    · exact a
    linarith only [neg,r,mul_lt_mul_of_pos_left y a]
  change n.2 = 0
  rcases lt_trichotomy n.2 0 with a|a|a
  · linarith only [neg,m,mul_lt_mul_of_neg_left u a]
  · exact a
  linarith only [neg,k,mul_lt_mul_of_pos_left v a]

def Apart (q p : V2) (a b : Turn) (f g : Bool) (S T : Set V2) : Prop :=
  ∃ (n : V2) (t : ℝ), n ≠ 0 ∧ (∀ z ∈ T, dot2 n z ≤ t) ∧
    ∀ z ∈ S, t ≤ dot2 n (forward p g b (forward q f a z))

theorem hands {q p : V2} {a b : Turn} {f g : Bool} {S T : Set V2}
    (hq : Base q) (hp : Base p) (ha : Close a) (hb : Close b)
    (s : Contains S) (t : Contains T) (h : Apart q p a b f g S T) :
    f = false ∧ g = false := by
  by_contra! no
  have bad : f = true ∨ g = true := by cases f <;> cases g <;> simp_all
  obtain ⟨n,c,nz,l,r⟩ := h
  have x := strict_support t (forward_probe hp hb bad) nz l
  have y := r _ (member s (inverse_probe hq ha f))
  rw [forward_inverse] at y
  exact x.not_ge y

end VertexDecision.Ten

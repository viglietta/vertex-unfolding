import VertexDecision.TenStep

noncomputable section
namespace VertexDecision.Ten
open Flare Branches
open Narrow (Small loss)
open WeakPrecision (cos_le)

structure Series (a : ℕ → Turn) (n : ℕ) (L r : ℝ) : Prop where
  pos : 0 < r
  cap : r ≤ 1/20000
  scale : 574/1000 ≤ L*r
  front : Narrow.Row a n
  pen : Small (a (n+1))
  last : Small (a (n+2))
  sector : (a (n+2)).s ≤ 7/1000
  first : Narrow.Separated (penTip (a n) (a (n+1)))
  second : EndSeparated r (endTip r (a (n+1)) (a (n+2)))

theorem series_bound {a : ℕ → Turn} {n : ℕ} {L r : ℝ}
    (h : Series a n L r) (big : 0 < L) :
    54*(a (n+2)).s < L*((1/2 : ℝ) ^ (2 ^ (n+3) : ℕ)) := by
  have x := pen_step (h.front.1 n le_rfl) h.pen h.first
  have y := end_step h.pen h.last h.pos h.cap h.scale big h.second
  have i : 0 ≤ 9*(a n).s := by linarith only [(h.front.1 n le_rfl).2.1]
  have j := pow_lt_pow_left₀ (Narrow.row_bound h.front) i (show (4:ℕ) ≠ 0 by decide)
  have k : 54*(a (n+1)).s^2 ≤ (9*(a n).s)^4 := by
    have u := pow_le_pow_left₀ h.pen.2.1 x 2
    linarith only [u,sq_nonneg ((a n).s^2)]
  rw [show n+3=n+1+2 by omega,pow_add,pow_mul]
  have z := mul_lt_mul_of_pos_left (k.trans_lt j) big
  change 54*(a (n+2)).s < L*((1/2 : ℝ) ^ (2 ^ (n+1) : ℕ))^4
  linarith only [z,y]

def corner (D t h r : ℝ) (a : Turn) : V2 :=
  ((-D,(D+2)*t+h-(12/5-2*r)) : V2) + a.act (-2,12/5-2*r)

def gap (t r : ℝ) (a : Turn) : ℝ :=
  (12/5-2*r-2*t)*(a.c-1) - (2+(12/5-2*r)*t)*a.s

def weight (D t h r : ℝ) (a : Turn) : ℝ :=
  -(corner D t h r a).1 + t*(corner D t h r a).2

def level (D t h off r : ℝ) (a : Turn) (c s : ℝ) : ℝ :=
  let z := corner D t h r a
  (z.2+t*z.1)*c + (-z.1+t*z.2)*s - off

theorem level_eq (D t h off r : ℝ) (a : Turn) (c s : ℝ) :
    level D t h off r a c s = (gap t r a+h)*c + weight D t h r a*s - off := by
  simp only [level,weight,corner,gap,Turn.act,Prod.fst_add,Prod.snd_add]
  ring

theorem gap_bounds {t r : ℝ} {a : Turn} (ha : Small a)
    (pr : 0 < r) (ur : r ≤ 1/20000) (lt : 0 ≤ t) (ut : t ≤ 1/100) :
    -(3*a.s) ≤ gap t r a ∧ gap t r a ≤ -2*a.s := by
  have l : 1-a.c ≤ 1/50*a.s := by
    nlinarith only [(loss ha).2,ha.2.1,mul_le_mul_of_nonneg_right ha.2.2 ha.2.1]
  have up : (12/5-2*r)*t ≤ 3/100 := by
    have t' := mul_le_mul_of_nonneg_right (show 12/5-2*r ≤ 3 by linarith only [pr]) lt
    linarith only [t',ut]
  have down : 0 ≤ (12/5-2*r)*t :=
    mul_nonneg (by linarith only [ur]) lt
  have p := mul_nonneg (show 0 ≤ 12/5-2*r-2*t by linarith only [ur,ut])
    (sub_nonneg.mpr (cos_le a))
  have q := mul_le_mul_of_nonneg_right
    (show 12/5-2*r-2*t ≤ 3 by linarith only [pr,lt]) (sub_nonneg.mpr (cos_le a))
  unfold gap
  constructor <;> linarith only [l,ha.2.1,p,q,mul_nonneg down ha.2.1,
    mul_le_mul_of_nonneg_right up ha.2.1]

theorem weight_bounds {D t h r : ℝ} {a : Turn} (ha : Small a)
    (pr : 0 < r) (ur : r ≤ 1/20000) (lt : 0 ≤ t) (ut : t ≤ 1/100)
    (lo : 1/2 ≤ D*t+h) (hi : D*t+h ≤ 2) :
    D ≤ weight D t h r a ∧ weight D t h r a ≤ D+3 := by
  have ca : 0 ≤ a.c := by linarith only [ha.1]
  have p := mul_le_mul ur (cos_le a) ca (by norm_num)
  have y : 0 ≤ (corner D t h r a).2 ∧ (corner D t h r a).2 ≤ 3 := by
    simp only [corner,Turn.act,Prod.snd_add]
    constructor <;> linarith only [ha.1,ha.2.1,ha.2.2,cos_le a,lo,hi,lt,ut,p,
      mul_nonneg pr.le ca,pr,ur]
  have q := mul_nonneg lt y.1
  have b := mul_le_mul ut y.2 y.1 (by norm_num)
  unfold weight
  simp only [corner,Turn.act,Prod.fst_add] at q b ⊢
  constructor <;> linarith only [ha.1,ha.2.1,ha.2.2,cos_le a,q,b,
    mul_le_mul ur ha.2.2 ha.2.1 (by norm_num),mul_nonneg pr.le ha.2.1]

theorem direct {D t h r : ℝ} {a : Turn} (ha : Small a)
    (pr : 0 < r) (ur : r ≤ 1/20000) (lt : 0 ≤ t) (ut : t ≤ 1/100)
    (lo : 1/2 ≤ D*t+h) (hi : D*t+h ≤ 2) (off : h ≤ 0)
    {c s : ℝ} (bc : 0 ≤ c) (bc' : c ≤ 1) (bs : 0 ≤ s)
    (test : level D t h h r a c s ≤ 0) : D*s ≤ 3*a.s := by
  rw [level_eq] at test
  have p := mul_le_mul_of_nonneg_right (gap_bounds ha pr ur lt ut).1 bc
  have q := mul_le_mul_of_nonneg_right bc' ha.2.1
  have z := mul_le_mul_of_nonpos_right bc' off
  have w := mul_le_mul_of_nonneg_right (weight_bounds ha pr ur lt ut lo hi).1 bs
  linarith only [test,p,q,z,w]

theorem reflection_impossible {L t h r q : ℝ} {a b : ℕ → Turn} {n m : ℕ}
    (left : Series a m L r) (right : Series b n L q) (big : 10 ≤ L)
    (lt : 0 ≤ t) (ut : t ≤ 1/100) (line : L*t = 11/20)
    (rise : 3/20 ≤ h) (top : h ≤ 1/5)
    {c s : ℝ} (bc : 99/100 ≤ c) (bu : c ≤ 1)
    (l : level (2*L) t h 0 r (a (m+2)) c s ≤ 0)
    (rr : level L t 0 0 q (b (n+2)) c (-s) ≤ 0) : False := by
  have g : 11/100 ≤ gap t r (a (m+2)) + h := by
    linarith only [(gap_bounds left.last left.pos left.cap lt ut).1,left.sector,rise]
  have x := mul_le_mul g bc (by norm_num) (by linarith only [g])
  have w := weight_bounds (D:=2*L) (h:=h) left.last left.pos left.cap lt ut
    (by linarith only [line,rise]) (by linarith only [line,top])
  rw [level_eq] at l
  rcases le_total 0 s with pos|neg
  · linarith only [l,x,mul_nonneg (show 0 ≤ weight (2*L) t h r (a (m+2)) by
      linarith only [w.1,big]) pos]
  have e := direct (D:=L) (h:=0) right.last right.pos right.cap lt ut
    (by linarith only [line]) (by linarith only [line]) le_rfl
    (by linarith only [bc]) bu (neg_nonneg.mpr neg) rr
  have low := mul_le_mul_of_nonpos_right (show weight (2*L) t h r (a (m+2)) ≤ 3*L by
    linarith only [w.2,big]) neg
  linarith only [x,l,e,right.sector,low]

theorem joint_entry {a : ℕ → Turn} {n : ℕ} {L D t h r : ℝ}
    (seq : Series a n L r) (big : 10 ≤ L) (span : L ≤ D)
    (lt : 0 ≤ t) (ut : t ≤ 1/100)
    (lo : 1/2 ≤ D*t+h) (hi : D*t+h ≤ 2) (off : h ≤ 0)
    {b : Turn} (bc : 0 ≤ b.c) (bs : 0 ≤ b.s)
    (test : level D t h h r (a (n+2)) b.c b.s ≤ 0)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    9 * |(b.c-1)*x + b.s*y| < (1/2 : ℝ) ^ (2 ^ (n+3) : ℕ) := by
  have lp : 0 < L := by linarith only [big]
  have aux := direct seq.last seq.pos seq.cap lt ut lo hi off bc (cos_le b) bs test
  have dc : 1-b.c ≤ b.s := by
    nlinarith only [b.unit,bc,bs,mul_nonneg bc bs]
  have dx : |(b.c-1)*x| ≤ b.s := by
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (cos_le b))]
    nlinarith only [dc,mul_le_mul_of_nonneg_left hx
      (neg_nonneg.mpr (sub_nonpos.mpr (cos_le b)))]
  have dy : |b.s*y| ≤ b.s := by
    rw [abs_mul,abs_of_nonneg bs]
    simpa using mul_le_mul_of_nonneg_left hy bs
  apply lt_of_mul_lt_mul_left _ lp.le
  have p := mul_le_mul_of_nonneg_left (abs_add_le ((b.c-1)*x) (b.s*y)) lp.le
  linarith only [p,aux,mul_le_mul_of_nonneg_left dx lp.le,mul_le_mul_of_nonneg_left dy lp.le,
    mul_le_mul_of_nonneg_right span bs,series_bound seq lp]

def receive (L r q : ℝ) (flip : Bool) (a b t : Turn) : Prop :=
  (if flip then level (2*L) (11/20/L) (3/20+3/5/L) 0 r a t.c t.s
   else level (2*L) (17/20/L) (-9/20) (-9/20) r a t.c t.s) ≤ 0 ∧
  level L (11/20/L) 0 0 q b t.c (-t.s) ≤ 0

theorem transmit {a b : ℕ → Turn} {r q L : ℝ} {m : ℕ}
    (left : Series a m L r) (right : Series b m L q)
    (big : 10000 ≤ L) {t : Turn} (coarse : 99/100 ≤ t.c)
    {flip : Bool} (h : receive L r q flip (a (m+2)) (b (m+2)) t) :
    flip = false ∧ ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      9 * |(t.c-1)*x + t.s*y| < (1/2 : ℝ) ^ (2 ^ (m+3) : ℕ) := by
  have lp : 0 < L := by linarith
  have eq : L*(11/20/L) = 11/20 := by field_simp
  have lt : 0 ≤ 11/20/L := by positivity
  have ut : 11/20/L ≤ 1/100 := by rw [div_le_iff₀ lp]; linarith
  obtain ⟨l,rh⟩ := h
  cases flip
  case true =>
    have rise : 3/20 ≤ 3/20+3/5/L := le_add_of_nonneg_right (by positivity)
    have top : 3/20+3/5/L ≤ 1/5 := by
      have : 3/5/L ≤ 1/20 := by rw [div_le_iff₀ lp]; linarith
      linarith
    exact (reflection_impossible left right
      (by linarith : 10 ≤ L) lt ut eq rise top coarse (cos_le t) l rh).elim
  refine ⟨rfl,fun x y hx hy => ?_⟩
  rcases le_total 0 t.s with sign|sign
  · have u : 17/20/L ≤ 1/100 := by rw [div_le_iff₀ lp]; linarith
    have e : (2*L)*(17/20/L) = 17/10 := by field_simp; ring
    exact joint_entry left (by linarith) (by linarith : L ≤ 2*L) (by positivity) u
      (by linarith : 1/2 ≤ 2*L*(17/20/L)+(-9/20))
      (by linarith) (by norm_num) (by linarith) sign l hx hy
  let s : Turn := ⟨t.c,-t.s,by simpa only [neg_sq] using t.unit⟩
  have u : 0 ≤ s.s := neg_nonneg.mpr sign
  have v : 0 ≤ s.c := by change 0 ≤ t.c; linarith
  have w := joint_entry right (by linarith) le_rfl lt ut
    (by linarith : 1/2 ≤ L*(11/20/L)+0)
    (by linarith) le_rfl v u rh hx (show |-y| ≤ 1 by simpa using hy)
  simpa only [s,neg_mul_neg] using w

end VertexDecision.Ten

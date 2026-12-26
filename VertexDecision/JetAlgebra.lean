import VertexDecision.JetSigns

noncomputable section
namespace VertexDecision.Jet
open SmallRoot

def Quad (n k e : ℕ) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  (∃ a b c, SmallRoot n k a ∧ SmallRoot n k b ∧ SmallRoot n k c ∧
    ∀ u, f u = a+u*(b+u*c)) ∧ Close e t x (f t)

def Lin (n k e : ℕ) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  (∃ a b, SmallRoot n k a ∧ SmallRoot n k b ∧ ∀ u, f u = a+u*b) ∧ Close e t x (f t)

variable {n k l e d : ℕ} {x y t u : ℝ} {f g : ℝ → ℝ}

theorem Quad.sign (q : Quad n k e t f x) (h : Early n k e t)
    (p : 0 < u) (m : u ≤ t) (v : 0 < f u) : 0 < x := by
  obtain ⟨⟨a,b,c,l,r,s,w⟩,z⟩ := q
  rw [w] at v z
  exact h.sign p m l r s v z

theorem Quad.neg (q : Quad n k e t f x) : Quad n k e t (fun u => -f u) (-x) := by
  obtain ⟨⟨a,b,c,l,r,s,w⟩,z⟩ := q
  exact ⟨⟨-a,-b,-c,l.neg,r.neg,s.neg,fun u => by simp only [w];ring⟩,z.neg⟩

theorem Quad.ne (q : Quad n k e t f x) (h : Early n k e t)
    (p : 0 < u) (m : u ≤ t) (v : f u ≠ 0) : x ≠ 0 := by
  rcases lt_or_gt_of_ne v with a|a
  · exact (neg_pos.mp (q.neg.sign h p m (neg_pos.mpr a))).ne
  exact (q.sign h p m a).ne'

theorem Quad.add (q : Quad n k e t f x) (r : Quad n k e t g y) :
    Quad n (addCost k k) (e+1) t (fun u => f u + g u) (x+y) := by
  obtain ⟨⟨a,b,c,l,r',s,w⟩,z⟩ := q
  obtain ⟨⟨a',b',c',l',m,t',v⟩,j⟩ := r
  exact ⟨⟨a+a',b+b',c+c',l.add l',r'.add m,s.add t',fun u => by simp only [w,v];ring⟩,z.add j⟩

theorem Quad.sub (q : Quad n k e t f x) (r : Quad n k e t g y) :
    Quad n (addCost k k) (e+1) t (fun u => f u - g u) (x-y) := by
  simp only [sub_eq_add_neg]
  exact q.add r.neg

theorem Quad.scale (q : Quad n k e t f x) (r : SmallRoot n l y) :
    Quad n (prodCost k l) (budget n l+e) t (fun u => f u*y) (x*y) := by
  obtain ⟨⟨a,b,c,l,m,s,w⟩,z⟩ := q
  refine ⟨⟨a*y,b*y,c*y,l.mul r,m.mul r,s.mul r,fun u => by simp only [w];ring⟩,?_⟩
  dsimp only
  rw [mul_comm x,mul_comm (f t)]
  exact z.scale r.le

theorem Quad.const (q : SmallRoot n k x) (p : 0 < t) :
    Quad n k e t (fun _ => x) x :=
  ⟨⟨x,0,0,q,zero q.1,zero q.1,by simp⟩,Close.refl p _⟩

theorem Lin.const (q : SmallRoot n k x) (p : 0 < t) :
    Lin n k e t (fun _ => x) x :=
  ⟨⟨x,0,q,zero q.1,by simp⟩,Close.refl p _⟩

theorem Lin.quad (q : Lin n k e t f x) : Quad n k e t f x := by
  obtain ⟨⟨a,b,l,m,w⟩,z⟩ := q
  exact ⟨⟨a,b,0,l,m,zero m.1,by simpa using w⟩,z⟩

theorem Lin.mono (q : Lin n k e t f x) (p : 0 < t) (a : k ≤ l) (b : e ≤ d) :
    Lin n l d t f x := by
  obtain ⟨⟨i,j,l,m,w⟩,z⟩ := q
  exact ⟨⟨i,j,l.mono le_rfl a,m.mono le_rfl a,w⟩,z.mono p b⟩

theorem Lin.neg (q : Lin n k e t f x) : Lin n k e t (fun u => -f u) (-x) := by
  obtain ⟨⟨a,b,l,m,w⟩,z⟩ := q
  exact ⟨⟨-a,-b,l.neg,m.neg,fun u => by simp only [w];ring⟩,z.neg⟩

theorem Lin.add (q : Lin n k e t f x) (r : Lin n k e t g y) :
    Lin n (addCost k k) (e+1) t (fun u => f u + g u) (x+y) := by
  obtain ⟨⟨a,b,l,m,w⟩,z⟩ := q
  obtain ⟨⟨a',b',l',m',w'⟩,z'⟩ := r
  exact ⟨⟨a+a',b+b',l.add l',m.add m',fun u => by simp only [w,w'];ring⟩,z.add z'⟩

theorem Lin.sub (q : Lin n k e t f x) (r : Lin n k e t g y) :
    Lin n (addCost k k) (e+1) t (fun u => f u - g u) (x-y) := by
  simp only [sub_eq_add_neg]
  exact q.add r.neg

theorem Lin.scale (q : Lin n k e t f x) (r : SmallRoot n l y) :
    Lin n (prodCost k l) (budget n l+e) t (fun u => f u*y) (x*y) := by
  obtain ⟨⟨a,b,l,m,w⟩,z⟩ := q
  refine ⟨⟨a*y,b*y,l.mul r,m.mul r,fun u => by simp only [w];ring⟩,?_⟩
  dsimp only
  rw [mul_comm x,mul_comm (f t)]
  exact z.scale r.le

theorem Lin.bound (q : Lin n k e t f x) (p : 0 < t) (s : t ≤ 1) : |f t| ≤ 2^(budget n k+1) := by
  obtain ⟨⟨a,b,l,m,w⟩,z⟩ := q
  rw [w]
  apply abs_add_pow l.le
  rw [abs_mul,abs_of_pos p]
  exact (mul_le_of_le_one_left (abs_nonneg _) s).trans m.le

def pair (k : ℕ) := addCost (prodCost k k) (prodCost k k)
def loss (n k e : ℕ) := budget n k+1+e+1+e+1

theorem Lin.mul (q : Lin n k e t f x) (r : Lin n k e t g y) (p : 0 < t) (s : t ≤ 1) :
    Quad n (pair k) (loss n k e) t (fun u => f u*g u) (x*y) := by
  have z := q.2.scale (r.2.bound (r.bound p s) s)
  have w := (r.2.scale (q.bound p s)).mono p
    (show budget n k+1+e ≤ budget n k+1+e+1+e by omega)
  have l := z.add w
  have close : Close (loss n k e) t (x*y) (f t*g t) := by
    unfold Close at l ⊢
    rw [show y*x+f t*y-(y*f t+f t*g t)=x*y-f t*g t by ring] at l
    exact l
  obtain ⟨⟨a,b,l,m,v⟩,_⟩ := q
  obtain ⟨⟨c,d,h,o,r⟩,_⟩ := r
  have lt : prodCost k k ≤ pair k := by unfold pair addCost prodCost;dsimp;omega
  exact ⟨⟨a*c,a*d+b*c,b*d,(l.mul h).mono le_rfl lt,(l.mul o).add (m.mul h),
    (m.mul o).mono le_rfl lt,fun u => by simp only [v,r];ring⟩,close⟩

end VertexDecision.Jet

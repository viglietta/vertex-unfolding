import VertexDecision.Bars

noncomputable section
namespace VertexDecision.Array
open Flare

variable {n m : ℕ}

abbrev Gap (n m : ℕ) := Axis (Fin n) (Fin m)
def addr : Gap n m → ℕ
  | .inl i => i.val
  | .inr (j,r) => n + 3*j.val + r.val

theorem inside (i : Gap n m) : addr i < n + 3*m := by
  rcases i with a|⟨a,b⟩ <;> simp only [addr] <;> omega

theorem unique : Function.Injective (addr : Gap n m → ℕ) := by
  rintro (a|⟨i,j⟩) (b|⟨k,l⟩) h
  all_goals simp only [addr] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

abbrev Map := ℕ → ℕ → V2

def Slides (p : Map) (N : ℕ) :=
  (∀ i ≤ N, ∀ j < N, (p i (j+1)).1 = (p i j).1) ∧
  (∀ i < N, ∀ j ≤ N, (p (i+1) j).2 = (p i j).2)

def xx (p : Map) (i : ℕ) := (p (i+1) 0).1 - (p i 0).1
def yy (p : Map) (j : ℕ) := (p 0 (j+1)).2 - (p 0 j).2
def delta (p : Map) (i j : ℕ) := p (i+1) (j+1) - p i j
def proj (p : V2) := p.1 - p.2

def across (p : Map) (i j : ℕ) :=
  ∃ w : V2, (p (i+1) j).1 = w.1 ∧ w.1 = (p (i+1) (j+1)).1 ∧
    proj (p i j) = proj w ∧ proj w = proj (p (i+2) (j+1))

def diag (p : Map) (i j : ℕ) := proj (p i j) = proj (p (i+1) (j+1))

def rod (p : Map) (i j : ℕ) (k : ℝ) := Socket.Test (delta p i j).1 (delta p i j).2 k

variable {p : Map} {N : ℕ}

theorem Slides.x (s : Slides p N) (i j : ℕ) (a : i ≤ N) (b : j ≤ N) :
    (p i j).1 = (p i 0).1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (s.1 i a j b).trans (ih (by omega))

theorem Slides.y (s : Slides p N) (i j : ℕ) (a : i ≤ N) (b : j ≤ N) :
    (p i j).2 = (p 0 j).2 := by
  induction i with
  | zero => rfl
  | succ i ih => exact (s.2 i a j b).trans (ih (by omega))

theorem Slides.diff (s : Slides p N) {i j : ℕ} (a : i < N) (b : j < N) :
    delta p i j = (xx p i, yy p j) := by
  ext <;> simp only [delta,Prod.fst_sub,Prod.snd_sub,xx,yy,
    s.x _ _ a b,s.x _ _ a.le b.le,s.y _ _ a b,s.y _ _ a.le b.le]

theorem Slides.single (s : Slides p N) {i j : ℕ} (a : i < N) (b : j < N) :
    diag p i j ↔ xx p i = yy p j := by
  unfold diag proj xx yy
  rw [s.x _ _ a b,s.y _ _ a b,s.x _ _ a.le b.le,s.y _ _ a.le b.le]
  constructor <;> intro h <;> linarith

theorem Slides.double (s : Slides p N) {i j : ℕ} (a : i+1 < N) (b : j < N) :
    across p i j ↔ xx p i + xx p (i+1) = yy p j := by
  have h : proj (p i j) = proj (p (i+2) (j+1)) ↔ xx p i + xx p (i+1) = yy p j := by
    unfold proj xx yy
    rw [s.x _ _ a b,s.y _ _ a b,s.x _ _ (by omega : i ≤ N) b.le,
      s.y _ _ (by omega : i ≤ N) b.le]
    constructor <;> intro e <;> linarith
  rw [← h]
  constructor
  · rintro ⟨_,_,_,r,t⟩
    exact r.trans t
  · intro e
    refine ⟨((p (i+1) j).1, (p (i+1) j).1-proj (p i j)),rfl,
      (s.1 _ a.le j b).symm,?_,?_⟩
    · simp [proj]
    · rw [← e]; simp [proj]

def Equation.stations (p : Map) (k : ℝ) (j : Fin m) : Equation (Fin n) → Prop :=
  let r := n+3*j.val
  fun q => match q with
  | .one i => xx p i.val = k
  | .add i l z => diag p r i.val ∧ diag p (r+1) l.val ∧ diag p z.val r ∧ across p r r
  | .inv i l => diag p i.val r ∧ diag p (r+2) l.val ∧ across p r r ∧
      diag p r (r+1) ∧ across p (r+1) (r+1) ∧ rod p r (r+2) k ∧ rod p (r+1) (r+2) 0

def Layout (E : Fin m → Equation (Fin n)) (p : Map) (k : ℝ) :=
  Slides p (n+3*m) ∧
  (∀ i : Fin n, k/2 ≤ xx p i.val ∧ xx p i.val ≤ 2*k ∧ diag p i.val i.val) ∧
  (∀ i < n+3*m, |xx p i| ≤ 1/10000000 ∧ |yy p i| ≤ 1/10000000) ∧
  ∀ j, (E j).stations p k j

theorem stations_iff (s : Slides p (n+3*m)) (k : ℝ) (j : Fin m) (q : Equation (Fin n)) :
    q.stations p k j ↔ q.mechanism k (fun i => xx p i.val) (fun i => yy p i.val)
      (blockAt (V := Fin n) (xx p ∘ addr) (yy p ∘ addr) j) := by
  let r := n+3*j.val
  have h0 : r < n+3*m := by unfold r; omega
  have h1 : r+1 < n+3*m := by unfold r; omega
  have h2 : r+2 < n+3*m := by unfold r; omega
  have hi (i : Fin n) : i.val < n+3*m := by omega
  cases q with
  | one i => rfl
  | add i l z =>
    change diag p r i.val ∧ diag p (r+1) l.val ∧ diag p z.val r ∧ across p r r ↔ _
    rw [s.single h0 (hi i),s.single h1 (hi l),s.single (hi z) h0,s.double h1 h0,eq_comm (a := xx p z.val) (b := yy p r)]
    rfl
  | inv i l =>
    change diag p i.val r ∧ diag p (r+2) l.val ∧ across p r r ∧
      diag p r (r+1) ∧ across p (r+1) (r+1) ∧ rod p r (r+2) k ∧ rod p (r+1) (r+2) 0 ↔ _
    unfold rod
    rw [s.single (hi i) h0, s.single h2 (hi l), s.double h1 h0,
      s.single h0 h1,s.double h2 h1,s.diff h0 h2,s.diff h1 h2,eq_comm (a := xx p i.val) (b := yy p r)]
    rfl

def prefixSum (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => prefixSum x i + x i

theorem prefix_bound {x : ℕ → ℝ} {k : ℝ} (h : ∀ i, |x i| ≤ k) (i : ℕ) :
    |prefixSum x i| ≤ i*k := by
  induction i with
  | zero => simp [prefixSum]
  | succ i ih =>
    rw [prefixSum,Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (h i))

def extend (x : Gap n m → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if h : ∃ j : Gap n m, addr j = i then x h.choose else 0

theorem extend_at (x : Gap n m → ℝ) : extend x ∘ addr = x := by
  funext j
  unfold Function.comp extend
  split
  · rename_i h; exact congrArg x (unique h.choose_spec)
  · rename_i h; exact (h ⟨j,rfl⟩).elim

theorem extend_bound {x : Gap n m → ℝ} {k : ℝ} (hk : 0 ≤ k) (b : ∀ j, |x j| ≤ k) (i : ℕ) :
    |extend x i| ≤ k := by
  unfold extend
  split
  · exact b _
  · simpa only [abs_zero] using hk

def make (x y : Gap n m → ℝ) : Map :=
  fun i j => (prefixSum (extend x) i, prefixSum (extend y) j)

theorem make_spec (x y : Gap n m → ℝ) :
    Slides (make x y) (n+3*m) ∧ xx (make x y) = extend x ∧ yy (make x y) = extend y := by
  refine ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,?_,?_⟩ <;>
    funext i <;> simp [make,xx,yy,prefixSum]

def Small (p : Map) (N : ℕ) (k : ℝ) :=
  ∀ i ≤ N, ∀ j ≤ N, |(p i j).1| ≤ N*(4*k) ∧ |(p i j).2| ≤ N*(4*k)

theorem read {k : ℝ} {E : Fin m → Equation (Fin n)} (hk : 0 < k)
    (tiny : k ≤ 1/100000000) (h : Layout E p k) : Satisfiable E := by
  obtain ⟨s,lim,b,t⟩ := h
  apply (mechanical_iff E hk tiny).mpr
  refine ⟨xx p ∘ addr,yy p ∘ addr,?_,fun i => b _ (inside i),?_⟩
  · intro i
    have u : i.val < n+3*m := by omega
    exact ⟨(lim i).1,(lim i).2.1,(s.single u u).mp (lim i).2.2⟩
  · intro j
    exact (stations_iff s k j _).mp (t j)

def Local (p : Map) (N : ℕ) (k : ℝ) :=
  ∀ i < N, |xx p i| ≤ 4*k ∧ |yy p i| ≤ 4*k

theorem realize {k : ℝ} {E : Fin m → Equation (Fin n)} (hk : 0 < k)
    (tiny : k ≤ 1/100000000) (h : Satisfiable E) :
    ∃ p, Layout E p k ∧ Local p (n+3*m) k ∧ Small p (n+3*m) k := by
  have small : ∃ x y, Mechanism E k x y ∧ ∀ i, |x i| ≤ 4*k ∧ |y i| ≤ 4*k := by
    obtain ⟨u,v,g,bd⟩ := encode hk (by linarith) h
    refine ⟨u,v,⟨g.1,?_,?_⟩,bd⟩
    · exact fun i => ⟨(bd i).1.trans (by linarith),(bd i).2.trans (by linarith)⟩
    · intro j
      have z := g.2 j
      cases e : E j with
      | one i => rw [e] at z; exact z
      | add i l r => rw [e] at z; exact z
      | inv i l =>
        rw [e] at z
        have a : |(blockAt u v j).a| ≤ 1/10000000 := (bd (.inr (j,0))).1.trans (by linarith)
        have b : |(blockAt u v j).b| ≤ 1/10000000 := (bd (.inr (j,1))).1.trans (by linarith)
        have c : |(blockAt u v j).t| ≤ 1/10000 := (bd (.inr (j,2))).2.trans (by linarith)
        have d : |k| ≤ 1/1000 := by rw [abs_of_pos hk]; linarith
        simp only [Equation.mechanism, Socket.test_iff a c d,
          Socket.test_iff b c (show |(0:ℝ)| ≤ 1/1000 by norm_num)]
        norm_num [Equation.test,bars] at z ⊢
        exact z
  obtain ⟨x,y,⟨lim,b,t⟩,bd⟩ := small
  obtain ⟨s,ex,ey⟩ := make_spec x y
  have ax := congrArg (fun w => w ∘ (addr : Gap n m → ℕ)) ex
  have ay := congrArg (fun w => w ∘ (addr : Gap n m → ℕ)) ey
  change xx (make x y) ∘ addr = extend x ∘ addr at ax
  change yy (make x y) ∘ addr = extend y ∘ addr at ay
  rw [extend_at] at ax ay
  have ux : (fun i : Fin n => xx (make x y) i.val) = x ∘ Sum.inl :=
    funext fun i => congrFun ax (.inl i)
  have uy : (fun i : Fin n => yy (make x y) i.val) = y ∘ Sum.inl :=
    funext fun i => congrFun ay (.inl i)
  refine ⟨make x y,⟨s,?_,?_,?_⟩,?_,?_⟩
  · intro i
    have a : i.val < n+3*m := by omega
    rw [s.single a a]
    have h1 : xx (make x y) i.val = x (.inl i) := congrFun ux i
    have h2 : yy (make x y) i.val = y (.inl i) := congrFun uy i
    rw [h1,h2]
    exact lim i
  · intro i _
    rw [ex,ey]
    exact ⟨extend_bound (by norm_num) (fun j => (b j).1) i,
      extend_bound (by norm_num) (fun j => (b j).2) i⟩
  · intro j
    rw [stations_iff s,ax,ay,ux,uy]
    exact t j
  · intro i _
    rw [ex,ey]
    exact ⟨extend_bound (by positivity) (fun j => (bd j).1) i,
      extend_bound (by positivity) (fun j => (bd j).2) i⟩
  · intro i hi j hj
    exact ⟨(prefix_bound (extend_bound (by positivity) (fun a => (bd a).1)) i).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)),
      (prefix_bound (extend_bound (by positivity) (fun a => (bd a).2)) j).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity))⟩

theorem local_iff (E : Fin m → Equation (Fin n)) {k : ℝ} (hk : 0 < k)
    (tiny : k ≤ 1/100000000) : Satisfiable E ↔ ∃ p, Layout E p k :=
  ⟨fun h => (realize hk tiny h).imp fun _ u => u.1, by rintro ⟨p,h⟩; exact read hk tiny h⟩

end VertexDecision.Array

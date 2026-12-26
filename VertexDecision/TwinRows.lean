import VertexDecision.TwinVector
import VertexDecision.LinearTransfer
import VertexDecision.DiskMount

noncomputable section
namespace VertexDecision.DiskSection
open Flare Flare.Sections
open scoped Classical

variable {s : Seeds} {n : ℕ}
abbrev Claim := ℝ → ℝ → ℝ → Prop

structure TestPair (s : Seeds) (n : ℕ) where
  strict : Bool
  first : Form
  last : Form
  a : Twin s n first.a last.a
  b : Twin s n first.b last.b
  c : Twin s n first.c last.c
  d : Twin s n first.d last.d

def checks (strict : Bool) (u : Form) (x y z : ℝ) :=
  if strict then 0 < u.a*x+u.b*y+u.c*z+u.d else 0 ≤ u.a*x+u.b*y+u.c*z+u.d

def Mirror (s : Seeds) (n : ℕ) (P Q : Claim) :=
  ∃ I : Type, Finite I ∧ ∃ t : I → TestPair s n,
    (∀ x y z, P x y z ↔ ∀ i, checks (t i).strict (t i).first x y z) ∧
    (∀ x y z, Q x y z ↔ ∀ i, checks (t i).strict (t i).last x y z)

namespace Mirror
variable {P Q U V : Claim}

theorem solve (h : Mirror s n P Q) (e : Agrees s (1000*(n+1))) :
    (∃ x y z, P x y z) → (∃ x y z, Q x y z) := by
  obtain ⟨I,fin,t,a,b⟩ := h
  rintro ⟨x,y,z,ok⟩
  obtain ⟨u,v,w,c⟩ := linear3 (fun i => (t i).strict)
    (fun i => (t i).a) (fun i => (t i).b) (fun i => (t i).c) (fun i => (t i).d) e
    ⟨x,y,z,(a x y z).mp ok⟩
  exact ⟨u,v,w,(b u v w).mpr c⟩

theorem reform (h : Mirror s n P Q) (a : ∀ x y z, P x y z ↔ U x y z)
    (b : ∀ x y z, Q x y z ↔ V x y z) : Mirror s n U V := by
  obtain ⟨I,f,t,p,q⟩ := h
  exact ⟨I,f,t,fun x y z => (a x y z).symm.trans (p x y z),
    fun x y z => (b x y z).symm.trans (q x y z)⟩

theorem both (h : Mirror s n P Q) (k : Mirror s n U V) :
    Mirror s n (fun x y z => P x y z ∧ U x y z) (fun x y z => Q x y z ∧ V x y z) := by
  obtain ⟨I,f,t,p,q⟩ := h
  obtain ⟨J,g,w,u,v⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim t w,?_,?_⟩
  · intro x y z
    rw [Sum.forall]
    exact and_congr (p x y z) (u x y z)
  · intro x y z
    rw [Sum.forall]
    exact and_congr (q x y z) (v x y z)

theorem all {I : Type} [Finite I] {A B : I → Claim} (h : ∀ i, Mirror s n (A i) (B i)) :
    Mirror s n (fun x y z => ∀ i, A i x y z) (fun x y z => ∀ i, B i x y z) := by
  choose J fin t p q using h
  let _ : ∀ i, Finite (J i) := fin
  refine ⟨Σ i, J i,inferInstance,fun a => t a.1 a.2,?_,?_⟩
  · intro x y z
    rw [Sigma.forall]
    exact forall_congr' (fun i => p i x y z)
  · intro x y z
    rw [Sigma.forall]
    exact forall_congr' (fun i => q i x y z)

variable {a b c d a' b' c' d' : ℝ}

theorem test (strict : Bool) (ha : Twin s n a a') (hb : Twin s n b b')
    (hc : Twin s n c c') (hd : Twin s n d d') :
    Mirror s n (checks strict ⟨a,b,c,d⟩) (checks strict ⟨a',b',c',d'⟩) := by
  refine ⟨Unit,inferInstance,fun _ => ⟨strict,⟨a,b,c,d⟩,⟨a',b',c',d'⟩,ha,hb,hc,hd⟩,?_,?_⟩ <;> simp

theorem weak (ha : Twin s n a a') (hb : Twin s n b b')
    (hc : Twin s n c c') (hd : Twin s n d d') :
    Mirror s n (fun x y z => 0 ≤ a*x+b*y+c*z+d) (fun x y z => 0 ≤ a'*x+b'*y+c'*z+d') :=
  test false ha hb hc hd

theorem strict (ha : Twin s n a a') (hb : Twin s n b b')
    (hc : Twin s n c c') (hd : Twin s n d d') :
    Mirror s n (fun x y z => 0 < a*x+b*y+c*z+d) (fun x y z => 0 < a'*x+b'*y+c'*z+d') :=
  test true ha hb hc hd

theorem horizontal (ha : Twin s n a a') (h : 0 ≤ a) (h' : 0 ≤ a') :
    Mirror s n (fun x _ _ => a*|x| ≤ 1) (fun x _ _ => a'*|x| ≤ 1) := by
  have e := (weak ha (Twin.zero _) (Twin.zero _) (Twin.one _)).both
    (weak ha.neg (Twin.zero _) (Twin.zero _) (Twin.one _))
  refine e.reform ?_ ?_ <;> intro x y z
  · rw [← abs_of_nonneg h,← abs_mul,abs_le]
    simp only [abs_of_nonneg h,zero_mul,add_zero,neg_mul]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith only [u,v]
  · rw [← abs_of_nonneg h',← abs_mul,abs_le]
    simp only [abs_of_nonneg h',zero_mul,add_zero,neg_mul]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith only [u,v]

theorem vertical (ha : Twin s n a a') (h : 0 ≤ a) (h' : 0 ≤ a') :
    Mirror s n (fun _ y _ => a*|y| ≤ 1) (fun _ y _ => a'*|y| ≤ 1) := by
  have e := (weak (Twin.zero _) ha (Twin.zero _) (Twin.one _)).both
    (weak (Twin.zero _) ha.neg (Twin.zero _) (Twin.one _))
  refine e.reform ?_ ?_ <;> intro x y z
  · rw [← abs_of_nonneg h,← abs_mul,abs_le]
    simp only [abs_of_nonneg h,zero_mul,add_zero,zero_add,neg_mul]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith only [u,v]
  · rw [← abs_of_nonneg h',← abs_mul,abs_le]
    simp only [abs_of_nonneg h',zero_mul,add_zero,zero_add,neg_mul]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith only [u,v]

end Mirror
end VertexDecision.DiskSection

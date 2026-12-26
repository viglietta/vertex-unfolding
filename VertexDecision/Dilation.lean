import VertexDecision.Upper

noncomputable section
namespace VertexDecision.Dilation
open Flare Flare.Sections
variable {V F : Type} {p : V → V3} {uses : F → V → Prop} {a : ℝ}

def mul (a : ℝ) (p : V → V3) (i : V) := a • p i

theorem distinct (h : 0 < a) (inj : Function.Injective p) : Function.Injective (mul a p) := by
  intro i j e
  apply inj
  exact smul_right_injective V3 h.ne' e

theorem face (h : 0 < a) (f : F) (x : V3) :
    FaceOn (mul a p) uses f (a • x) ↔ FaceOn p uses f x := by
  constructor
  · rintro ⟨i,m,e⟩
    exact ⟨i,m,smul_right_injective V3 h.ne' e⟩
  · rintro ⟨i,m,rfl⟩
    exact ⟨i,m,rfl⟩

theorem spread {s t : V3 → Prop} (maps : ∀ x, s x → t (a • x)) {x} (hx : Hull s x) :
    Hull t (a • x) := by
  induction hx with
  | vertex h => exact .vertex (maps _ h)
  | between b l r _ _ u v =>
    rw [smul_add,smul_comm a (1-b),smul_comm a b]
    exact .between b l r u v

def form (a : ℝ) (l : Form) : Form := ⟨l.a,l.b,l.c,a*l.d⟩

theorem value (l : Form) (a : ℝ) (x : V3) :
    (form a l).atPt (a • x) = a * l.atPt x := by
  simp [Form.atPt,form]
  ring

theorem plane (a : ℝ) {f : F} {l : Form} (e : ∀ x, FaceOn p uses f x → l.atPt x = 0) :
    ∀ x, FaceOn (mul a p) uses f x → (form a l).atPt x = 0 := by
  rintro x ⟨i,m,rfl⟩
  rw [mul,value,e _ ⟨i,m,rfl⟩,mul_zero]

theorem across (h : 0 < a) {f g : F} (w : Across (FaceOn p uses f) (FaceOn p uses g)) :
    Across (FaceOn (mul a p) uses f) (FaceOn (mul a p) uses g) := by
  obtain ⟨l,u,x,v,e⟩ := w
  exact ⟨form a l,plane a u,a • x,(face h g x).mpr v,by rw [value]; exact mul_ne_zero h.ne' e⟩

theorem sphere [Fintype F] [Fintype V] {adj : V → V → Prop}
    (h : 0 < a) (P : PolyhedralSphere (FaceOn p uses) p uses adj) :
    PolyhedralSphere (FaceOn (mul a p) uses) (mul a p) uses adj := by
  refine ⟨distinct h P.distinct,rfl,?_,P.occupied,P.surface,P.simple,P.both,P.twoSides,
    P.boundary,?_,?_,P.shared,?_,P.closed,P.links,P.connected,P.euler,P.size,P.threeConnected⟩
  · intro f
    obtain ⟨l,u,x,b⟩ := P.planar f
    exact ⟨form a l,plane a u,a • x,by rw [value]; exact mul_ne_zero h.ne' b⟩
  · intro f i j e x y
    obtain ⟨l,b,c,d⟩ := P.convex f i j e x y
    refine ⟨form a l,by rw [mul,value,b,mul_zero],by rw [mul,value,c,mul_zero],?_⟩
    intro k u v w
    rw [mul,value]
    exact mul_pos h (d k u v w)
  · intro f g x
    constructor
    · rintro ⟨u,v⟩
      have back (i : F) (z : V3) (m : FaceOn (mul a p) uses i z) :
          FaceOn p uses i (a⁻¹ • z) := by
        obtain ⟨j,q,rfl⟩ := m
        exact ⟨j,q,by rw [mul,inv_smul_smul₀ h.ne']⟩
      have z := (P.proper f g _).mp ⟨spread (back f) u,spread (back g) v⟩
      conv => rhs; rw [← smul_inv_smul₀ h.ne' x]
      exact spread (fun y e => ⟨(face h f y).mpr e.1,(face h g y).mpr e.2⟩) z
    · intro w
      exact ⟨w.mono fun _ e => e.1,w.mono fun _ e => e.2⟩
  · intro f g i j n m b c d e
    exact (P.nonflat f g i j n m b c d e).imp (across h) (across h)

def stretch (a : ℝ) (g : F → V → V2) (f : F) (i : V) := a • g f i

theorem product (a : ℝ) (n x : V2) : dot2 n (a • x) = a * dot2 n x := by
  simp [dot2]; ring

theorem conditions (h : 0 < a) {root : F} {g : F → V → V2} {r : F → ℝ}
    (ok : Conditions p uses root g r) : Conditions (mul a p) uses root (stretch a g) r := by
  refine ⟨?_,?_,?_⟩
  · intro f i j hi hj
    have e := ok.1 f i j hi hj
    simp only [sq2,sq3,dot2,dot3,stretch,mul,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e ⊢
    linear_combination a^2 * e
  · intro f z n
    rcases ok.2.1 f z n with ⟨u,t,nz,e⟩|⟨u,t,nz,e⟩|⟨u,t,nz,left,right⟩
    · refine .inl ⟨u,a*t,nz,?_⟩
      rintro _ ⟨i,m,rfl⟩
      rw [stretch,product,e _ ⟨i,m,rfl⟩]
    · refine .inr (.inl ⟨u,a*t,nz,?_⟩)
      rintro _ ⟨i,m,rfl⟩
      rw [stretch,product,e _ ⟨i,m,rfl⟩]
    · refine .inr (.inr ⟨u,a*t,nz,?_,?_⟩)
      · rintro _ ⟨i,m,rfl⟩
        rw [stretch,product]
        exact mul_le_mul_of_nonneg_left (left _ ⟨i,m,rfl⟩) h.le
      · rintro _ ⟨i,m,rfl⟩
        rw [stretch,product]
        exact mul_le_mul_of_nonneg_left (right _ ⟨i,m,rfl⟩) h.le
  · intro y
    rcases ok.2.2 y with e|⟨x,lt,i,m,k,w⟩
    · exact .inl e
    · exact .inr ⟨x,lt,i,m,k,by rw [stretch,stretch,w]⟩

theorem equivalent [Fintype F] (root : F) (h : 0 < a) (inj : Function.Injective p) :
    (∃ d : Development (FaceOn p uses), d.connected) ↔
      ∃ d : Development (FaceOn (mul a p) uses), d.connected := by
  rw [development_iff rfl inj root,development_iff rfl (distinct h inj) root]
  constructor
  · rintro ⟨g,r,w⟩
    exact ⟨_,_,conditions h w⟩
  · rintro ⟨g,r,w⟩
    have e := conditions (inv_pos.mpr h) w
    have q : mul a⁻¹ (mul a p) = p := funext fun _ => inv_smul_smul₀ h.ne' _
    rw [q] at e
    exact ⟨_,_,e⟩

end VertexDecision.Dilation

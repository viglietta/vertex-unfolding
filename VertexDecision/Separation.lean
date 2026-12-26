import Flare.Surface
import Mathlib.Analysis.Convex.Topology

noncomputable section

namespace VertexDecision.Separation
open Flare Flare.Sections Filter Topology

def xy (x : V3) : V2 := (x.1,x.2.1)

def BoundedLift (M : ℝ) (R T : Set V3) : Prop :=
  ∀ x ∈ T, x ∈ R ∨ ∃ r v : V3, ∃ t : ℝ,
    Hull (· ∈ R) r ∧ x = r + t • v ∧ 0 < t ∧ 0 < v.2.2 ∧ |v.1|+|v.2.1| ≤ 20*M*v.2.2

def Shallow (M : ℝ) (l : Form) : Prop :=
  l.c = 1 ∧ 40*M*|l.a| ≤ 1 ∧ 40*M*|l.b| ≤ 1

def Screen (M : ℝ) (F R : Set V3) : Prop :=
  ∃ l : Form, Shallow M l ∧ (∀ x ∈ F, l.atPt x ≤ 0) ∧
    ∀ x ∈ R, 0 ≤ l.atPt x ∧ (l.atPt x = 0 → x ∈ F)

variable {M : ℝ} {F R T : Set V3}

theorem shallow_increases {l : Form} (s : Shallow M l) (mp : 0 < M)
    (x v : V3) {t : ℝ} (ht : 0 < t) (vz : 0 < v.2.2)
    (speed : |v.1|+|v.2.1| ≤ 20*M*v.2.2) :
    l.atPt x < l.atPt (x + t • v) := by
  have aux (a b : ℝ) (h : 40*M*|a| ≤ 1) : -(40*M*(a*b)) ≤ |b| := by
    have w := mul_le_mul_of_nonneg_right h (abs_nonneg b)
    have k := mul_le_mul_of_nonneg_left (neg_le_abs (a*b)) (by positivity : 0 ≤ 40*M)
    rw [abs_mul] at k
    linarith only [k,w]
  have ax := aux _ v.1 s.2.1
  have by' := aux _ v.2.1 s.2.2
  have pos : 0 < l.a*v.1 + l.b*v.2.1 + v.2.2 := by
    apply pos_of_mul_pos_left (b := M) _ mp.le
    linarith only [ax, by', speed, mul_pos mp vz]
  simp only [Form.atPt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, s.1]
  linarith only [mul_pos ht pos]

theorem Screen.separated (h : Screen M F R) (mp : 0 < M) (lift : BoundedLift M R T) :
    Separated (· ∈ T) (· ∈ F) := by
  obtain ⟨l,s,low,high⟩ := h
  refine ⟨l,?_,low⟩
  intro x hx
  rcases lift x hx with hr | ⟨r,v,t,hr,rfl,ht,vz,speed⟩
  · exact high x hr
  · have nn : 0 ≤ l.atPt r :=
      (Hull.high (q := (· ∈ F)) l high hr).1
    have strict := lt_of_le_of_lt nn (shallow_increases s mp r v ht vz speed)
    exact ⟨strict.le,fun e => False.elim (strict.ne' e)⟩

theorem Screen.proper (h : Screen M F R) (mp : 0 < M) (lift : BoundedLift M R T) (p : V3) :
    Hull (· ∈ F) p ∧ Hull (· ∈ T) p ↔ Hull (fun x => x ∈ F ∧ x ∈ T) p := by
  constructor
  · exact fun ⟨a,b⟩ => common_hull (h.separated mp lift) (fun _ ht hf => ⟨hf,ht⟩) b a
  · exact fun z => ⟨Hull.mono (fun _ a => a.1) z, Hull.mono (fun _ a => a.2) z⟩

private theorem sq_pos (x : V2) (h : x ≠ 0) : 0 < sq2 x := by
  by_contra! k
  have p : x.1 = 0 := by
    by_contra ne
    unfold sq2 dot2 at k
    linarith only [k,sq_pos_of_ne_zero ne,mul_self_nonneg x.2]
  have q : x.2 = 0 := by
    by_contra ne
    unfold sq2 dot2 at k
    linarith only [k,sq_pos_of_ne_zero ne,mul_self_nonneg x.1]
  exact h (Prod.ext p q)

theorem positive_functional (S : Set V2) (fin : S.Finite)
    (avoid : (0 : V2) ∉ convexHull ℝ S) : ∃ u : V2, ∀ x ∈ S, 0 < dot2 u x := by
  by_cases empty : S.Nonempty
  · have ne : (convexHull ℝ S).Nonempty := empty.mono (subset_convexHull ℝ S)
    have cont : Continuous sq2 := by unfold sq2 dot2; fun_prop
    obtain ⟨u,hu,minimal⟩ := (fin.isCompact_convexHull ℝ).exists_isMinOn ne cont.continuousOn
    have h : 0 < sq2 u := sq_pos u (fun e => avoid (e ▸ hu))
    refine ⟨u,?_⟩
    intro x hx
    by_contra! k
    have sx : 0 ≤ sq2 x := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    let t := sq2 u / (sq2 u + sq2 x)
    have tp : 0 < t := div_pos h (add_pos_of_pos_of_nonneg h sx)
    have t1 : t ≤ 1 := (div_le_one (add_pos_of_pos_of_nonneg h sx)).mpr
      (le_add_of_nonneg_right sx)
    have te : t * (sq2 u + sq2 x) = sq2 u := div_mul_cancel₀ _ (by positivity)
    have member := convex_convexHull ℝ S hu (subset_convexHull ℝ S hx)
      (sub_nonneg.mpr t1) tp.le (sub_add_cancel 1 t)
    have m : sq2 u ≤ sq2 ((1-t) • u + t • x) := minimal member
    have id : sq2 ((1-t) • u + t • x) =
        sq2 u - 2*t*sq2 u + t^2*(sq2 u + sq2 x) + 2*(1-t)*t*dot2 u x := by
      simp only [sq2,dot2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have bad := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr t1) tp.le) k
    linarith only [m,id,bad,mul_pos tp h,congrArg (fun z => t*z) te]
  · exact ⟨0,fun x hx => False.elim (empty ⟨x,hx⟩)⟩

def High (H : ℝ) (F : Set V3) : Set V3 := {x | x ∈ F ∧ x.2.2 = H}

def Extreme (S : Set V3) (x : V3) : Prop :=
  ∀ a b, Hull (· ∈ S) a → Hull (· ∈ S) b → ∀ t : ℝ, 0 < t → t < 1 →
    (1-t) • a + t • b = x → a = x

def VertexOnly (F R : Set V3) : Prop :=
  ∀ x, Hull (· ∈ F) x → Hull (· ∈ R) x → Extreme F x ∧ Extreme R x

private theorem level_hull {H : ℝ} {x : V3} (h : ∀ p ∈ F, p.2.2 = H)
    (hx : Hull (· ∈ F) x) : x.2.2 = H := by
  induction hx with
  | vertex v => exact h _ v
  | between t _ _ _ _ h₁ h₂ =>
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h₁, h₂]
    ring

def Diffs (F R : Set V3) : Set V2 :=
  {d | ∃ f r, Hull (· ∈ F) f ∧ Hull (· ∈ R) r ∧ f ≠ r ∧ d = xy r - xy f}

theorem VertexOnly.convex (h : VertexOnly F R) : Convex ℝ (Diffs F R) := by
  rintro _ ⟨f,r,hf,hr,ne,rfl⟩ _ ⟨g,s,hg,hs,ne',rfl⟩ a b ha hb hab
  rcases ha.eq_or_lt with e|ap
  · subst a
    simp only [zero_add] at hab
    subst b
    rw [zero_smul, one_smul, zero_add]
    exact ⟨g,s,hg,hs,ne',rfl⟩
  rcases hb.eq_or_lt with e|bp
  · subst b
    simp only [add_zero] at hab
    subst a
    rw [zero_smul, one_smul, add_zero]
    exact ⟨f,r,hf,hr,ne,rfl⟩
  have h₁ : Hull (· ∈ F) (a • f + b • g) :=
    (show 1-b = a by linarith) ▸ Hull.between b bp (by linarith) hf hg
  have h₂ : Hull (· ∈ R) (a • r + b • s) :=
    (show 1-b = a by linarith) ▸ Hull.between b bp (by linarith) hr hs
  refine ⟨_,_,h₁,h₂,?_,?_⟩
  · intro e
    have both := h _ h₁ (e.symm ▸ h₂)
    have f₀ := both.1 f g hf hg b bp (by linarith)
      (by rw [show 1-b = a by linarith])
    have r₀ := both.2 r s hr hs b bp (by linarith)
      (by rw [show 1-b = a by linarith]; exact e.symm)
    exact ne (f₀.trans r₀.symm)
  · apply Prod.ext <;> simp [xy] <;> ring

theorem VertexOnly.planar {H : ℝ} (h : VertexOnly (High H F) R)
    (fin : F.Finite) (rin : R.Finite) (height : ∀ r ∈ R, r.2.2 = H) :
    ∃ u, ∀ f ∈ High H F, ∀ r ∈ R, f ≠ r → 0 < dot2 u (xy r - xy f) := by
  let pairs := {p : V3 × V3 | p.1 ∈ High H F ∧ p.2 ∈ R ∧ p.1 ≠ p.2}
  let vectors := (fun p : V3 × V3 => xy p.2 - xy p.1) '' pairs
  have pf : pairs.Finite := (fin.prod rin).subset (fun _ m => ⟨m.1.1,m.2.1⟩)
  have sub : vectors ⊆ Diffs (High H F) R := by
    rintro _ ⟨⟨f,r⟩,m,rfl⟩
    exact ⟨f,r,.vertex m.1,.vertex m.2.1,m.2.2,rfl⟩
  have avoid : (0 : V2) ∉ convexHull ℝ vectors := by
    intro bad
    obtain ⟨f,r,hf,hr,ne,e⟩ := convexHull_min sub h.convex bad
    have eq := sub_eq_zero.mp e.symm
    apply ne
    exact Prod.ext (congrArg (fun t : V2 => t.1) eq.symm)
      (Prod.ext (congrArg (fun t : V2 => t.2) eq.symm)
        ((level_hull (F := High H F) (fun _ z => z.2) hf).trans (level_hull height hr).symm))
  obtain ⟨u,hu⟩ := positive_functional vectors (pf.image _) avoid
  exact ⟨u,fun f hf r hr ne => hu _ ⟨(f,r),⟨hf,hr,ne⟩,rfl⟩⟩

def Ordered (l : Form) (F R : Set V3) : Prop :=
  ∀ f ∈ F, ∀ r ∈ R, f ≠ r → l.atPt f < l.atPt r

theorem Ordered.screen {l : Form} (order : Ordered l F R) (sh : Shallow M l)
    (fin : F.Finite) (pop : F.Nonempty) : Screen M F R := by
  obtain ⟨x,hx,top⟩ := fin.exists_maximalFor l.atPt _ pop
  let k : Form := ⟨l.a,l.b,l.c,l.d-l.atPt x⟩
  have id (y : V3) : k.atPt y = l.atPt y - l.atPt x := by
    simp only [Form.atPt, k]
    ring
  refine ⟨k,sh,?_,?_⟩
  · intro y hy
    rw [id]
    apply sub_nonpos.mpr
    exact le_of_not_gt (fun bad => bad.not_ge (top hy bad.le))
  · intro y hy
    rw [id]
    by_cases eq : x = y
    · subst y
      exact ⟨by simp,fun _ => hx⟩
    have pos := sub_pos.mpr (order x hx y hy eq)
    exact ⟨pos.le,fun bad => False.elim (pos.ne' bad)⟩

def inclined (t : ℝ) (u : V2) : Form := ⟨t*u.1,t*u.2,1,0⟩

theorem VertexOnly.incline {H : ℝ} (h : VertexOnly (High H F) R)
    (M : ℝ) (fin : F.Finite) (rin : R.Finite)
    (low : ∀ f ∈ F, f.2.2 ≤ H) (height : ∀ r ∈ R, r.2.2 = H) :
    ∃ l, Shallow M l ∧ Ordered l F R := by
  obtain ⟨u,positive⟩ := h.planar fin rin height
  have shall : ∀ᶠ t : ℝ in 𝓝 0, Shallow M (inclined t u) := by
    have aux (x : ℝ) : ∀ᶠ t : ℝ in 𝓝 0, 40*M*|t*x| < 1 :=
      (show Continuous (fun t : ℝ => 40*M*|t*x|) by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simp)
    exact ((aux u.1).and (aux u.2)).mono fun _ h => ⟨rfl,h.1.le,h.2.le⟩
  have ordered : ∀ᶠ t : ℝ in 𝓝[>] 0, Ordered (inclined t u) F R := by
    unfold Ordered
    refine fin.eventually_all.mpr ?_
    intro f hf
    refine rin.eventually_all.mpr ?_
    intro r hr
    by_cases same : f = r
    · exact Eventually.of_forall (fun _ ne => False.elim (ne same))
    rcases (low f hf).eq_or_lt with eq|lt
    · have pos := positive f ⟨hf,eq⟩ r hr same
      filter_upwards [self_mem_nhdsWithin] with t ht
      intro _
      have tp : 0 < t := ht
      have prod := mul_pos tp pos
      simp only [inclined,Form.atPt,xy,dot2,Prod.fst_sub,Prod.snd_sub] at prod ⊢
      linarith only [prod,eq,height r hr]
    · have cont (z : V3) : Continuous (fun t : ℝ => (inclined t u).atPt z) := by
        unfold inclined Form.atPt
        fun_prop
      have ok : (inclined 0 u).atPt f < (inclined 0 u).atPt r := by
        simpa [inclined,Form.atPt,height r hr] using lt
      have near := (cont f).continuousAt.eventually_lt (cont r).continuousAt ok
      exact (near.filter_mono nhdsWithin_le_nhds).mono (fun _ e _ => e)
  obtain ⟨t,hs,ho⟩ := ((shall.filter_mono nhdsWithin_le_nhds).and ordered).exists
  exact ⟨_,hs,ho⟩

theorem disjoint_case (dis : ∀ x, Hull (· ∈ F) x → Hull (· ∈ R) x → False) :
    VertexOnly F R := fun x f r => (dis x f r).elim

theorem Ordered.stable {l : Form} (order : Ordered l F R)
    (fin : F.Finite) (rin : R.Finite) {α : Type} {μ : Filter α} (g : α → V3 → V3)
    (lim : ∀ x, Tendsto (fun t => g t x) μ (𝓝 x)) :
    ∀ᶠ t in μ, Ordered l (g t '' F) (g t '' R) := by
  have cont : Continuous l.atPt := by unfold Form.atPt; fun_prop
  have all : ∀ᶠ t in μ, ∀ x ∈ F, ∀ y ∈ R, x ≠ y → l.atPt (g t x) < l.atPt (g t y) := by
    refine fin.eventually_all.mpr fun x hx => rin.eventually_all.mpr fun y hy => ?_
    by_cases same : x = y
    · exact Eventually.of_forall fun _ ne => False.elim (ne same)
    · exact ((cont.continuousAt.tendsto.comp (lim x)).eventually_lt
        (cont.continuousAt.tendsto.comp (lim y)) (order x hx y hy same)).mono fun _ h _ => h
  filter_upwards [all] with t ht
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
  exact ht x hx y hy (fun e => ne (congrArg (g t) e))

theorem VertexOnly.stable {H : ℝ} (h : VertexOnly (High H F) R)
    (M : ℝ) (fin : F.Finite) (rin : R.Finite) (pop : F.Nonempty)
    (low : ∀ f ∈ F, f.2.2 ≤ H) (height : ∀ r ∈ R, r.2.2 = H)
    {α : Type} {μ : Filter α} (g : α → V3 → V3)
    (lim : ∀ x, Tendsto (fun t => g t x) μ (𝓝 x)) :
    ∀ᶠ t in μ, Screen M (g t '' F) (g t '' R) := by
  obtain ⟨l,sh,order⟩ := h.incline M fin rin low height
  filter_upwards [order.stable fin rin g lim] with t ht
  exact ht.screen sh (fin.image _) (pop.image _)

def FlatFace (F : Set V3) : Prop :=
  ∃ l : Form, (∀ x ∈ F, l.atPt x = 0) ∧ ∃ x, l.atPt x ≠ 0

def StrictEdge (F : Set V3) (a b : V3) : Prop :=
  a ∈ F ∧ b ∈ F ∧ ∃ l : Form, l.atPt a = 0 ∧ l.atPt b = 0 ∧
    ∀ x ∈ F, x ≠ a → x ≠ b → 0 < l.atPt x

def orient (a b x : V3) : ℝ :=
  (b.1-a.1)*(x.2.1-a.2.1) - (b.2.1-a.2.1)*(x.1-a.1)

private def rise (a b x : V3) : ℝ :=
  (b.1-a.1)*(x.2.2-a.2.2) - (b.2.2-a.2.2)*(x.1-a.1)

private theorem edge_eval (l : Form) {a b : V3} (ha : l.atPt a = 0)
    (hb : l.atPt b = 0) (x : V3) :
    (b.1-a.1)*l.atPt x = l.b*orient a b x + l.c*rise a b x := by
  unfold Form.atPt at *
  unfold orient rise
  linear_combination (b.1-x.1)*ha + (x.1-a.1)*hb

private theorem FlatFace.cross {a b x y : V3} (flat : FlatFace F)
    (ab : b.1 ≠ a.1) (ha : a ∈ F) (hb : b ∈ F) (hx : x ∈ F) (hy : y ∈ F) :
    orient a b x * rise a b y = orient a b y * rise a b x := by
  obtain ⟨l,hl,z,hz⟩ := flat
  have nonzero : l.b ≠ 0 ∨ l.c ≠ 0 := by
    by_contra! h
    have e := edge_eval l (hl a ha) (hl b hb) z
    rw [h.1,h.2,zero_mul,zero_mul,zero_add] at e
    exact (mul_ne_zero (sub_ne_zero.mpr ab) hz) e
  have ex := edge_eval l (hl a ha) (hl b hb) x
  have ey := edge_eval l (hl a ha) (hl b hb) y
  rw [hl x hx, mul_zero] at ex
  rw [hl y hy, mul_zero] at ey
  rcases nonzero with nb|nc
  · apply mul_left_cancel₀ nb
    linear_combination rise a b x * ey - rise a b y * ex
  · apply mul_left_cancel₀ nc
    linear_combination orient a b y * ex - orient a b x * ey

theorem StrictEdge.propagate {a b x : V3} {k : Form} (edge : StrictEdge F a b)
    (flat : FlatFace F) (ab : b.1 ≠ a.1) (ha : k.atPt a = 0) (hb : k.atPt b = 0)
    (hx : x ∈ F) (neg : k.atPt x < 0) : ∀ y ∈ F, k.atPt y ≤ 0 := by
  obtain ⟨fa,fb,l,la,lb,pos⟩ := edge
  have xp := pos x hx (fun e => neg.ne (e.symm ▸ ha)) (fun e => neg.ne (e.symm ▸ hb))
  intro y hy
  by_cases ya : y = a
  · exact le_of_eq (ya.symm ▸ ha)
  by_cases yb : y = b
  · exact le_of_eq (yb.symm ▸ hb)
  have yp := pos y hy ya yb
  have scale : k.atPt y * l.atPt x = k.atPt x * l.atPt y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ab))
    rw [pow_two, mul_mul_mul_comm, edge_eval _ ha hb, edge_eval _ la lb,
        mul_mul_mul_comm (b.1-a.1) (b.1-a.1), edge_eval _ ha hb, edge_eval _ la lb]
    linear_combination (k.c*l.b-k.b*l.c) * flat.cross ab fa fb hx hy
  apply nonpos_of_mul_nonpos_left _ xp
  rw [scale]
  exact mul_nonpos_of_nonpos_of_nonneg neg.le yp.le

def through (a b : V3) (s : ℝ) : Form :=
  let tx := -(b.2.2-a.2.2)/(b.1-a.1) - s*(b.2.1-a.2.1)
  let ty := s*(b.1-a.1)
  ⟨tx,ty,1,-tx*a.1-ty*a.2.1-a.2.2⟩

theorem through_eval (a b x : V3) (s : ℝ) :
    (through a b s).atPt x =
      x.2.2-a.2.2 - (b.2.2-a.2.2)/(b.1-a.1)*(x.1-a.1) + s*orient a b x := by
  simp only [through,Form.atPt,orient, neg_div]
  ring

private theorem through_endpoints {a b : V3} (ab : b.1 ≠ a.1) (s : ℝ) :
    (through a b s).atPt a = 0 ∧ (through a b s).atPt b = 0 := by
  rw [through_eval,through_eval,div_mul_cancel₀ _ (sub_ne_zero.mpr ab)]
  unfold orient
  constructor <;> ring

def Rim (a b c : V3) : Set V3 := {a,b,c}

private theorem through_screen {a b c w : V3} {s : ℝ}
    (flat : FlatFace F) (edge : StrictEdge F a b)
    (ab : b.1 ≠ a.1) (wc : w ∈ F) (sh : Shallow M (through a b s))
    (pos : 0 < (through a b s).atPt c) (neg : (through a b s).atPt w < 0) :
    Screen M F (Rim a b c) := by
  obtain ⟨ha,hb⟩ := through_endpoints ab s
  refine ⟨_,sh,edge.propagate flat ab ha hb wc neg,?_⟩
  intro x hx
  rcases (show x = a ∨ x = b ∨ x = c from hx) with rfl | rfl | rfl
  · exact ⟨ha.ge,fun _ => edge.1⟩
  · exact ⟨hb.ge,fun _ => edge.2.1⟩
  · exact ⟨pos.le, fun bad => False.elim (pos.ne' bad)⟩

private theorem choose_tilt (a b c w : V3) (M : ℝ)
    (hb : b.2.2 = a.2.2) (hc : c.2.2 = a.2.2)
    (ori : orient a b c ≠ 0) (hw : w.2.2 < a.2.2 ∨
      w.2.2 = a.2.2 ∧ orient a b c * orient a b w < 0) :
    ∃ s : ℝ, 40*M*|(through a b s).a| < 1 ∧ 40*M*|(through a b s).b| < 1 ∧
      0 < (through a b s).atPt c ∧ (through a b s).atPt w < 0 := by
  let k (t : ℝ) := through a b (t * orient a b c)
  have ax : ∀ᶠ t : ℝ in 𝓝 0, 40*M*|(k t).a| < 1 :=
    (show Continuous (fun t => 40*M*|(k t).a|) by
      simp only [k,through]; fun_prop).continuousAt.eventually_lt continuousAt_const
      (by simp [k,through,hb])
  have ay : ∀ᶠ t : ℝ in 𝓝 0, 40*M*|(k t).b| < 1 :=
    (show Continuous (fun t => 40*M*|(k t).b|) by
      simp only [k,through]; fun_prop).continuousAt.eventually_lt continuousAt_const
      (by simp [k,through])
  have neg : ∀ᶠ t : ℝ in 𝓝[>] 0, (k t).atPt w < 0 := by
    rcases hw with less|⟨eq,prod⟩
    · have cont : Continuous (fun t => (k t).atPt w) := by
        simp only [k,through_eval]
        fun_prop
      have h := cont.continuousAt.eventually_lt continuousAt_const
        (show (k 0).atPt w < 0 by simpa [k,through_eval, hb,sub_neg] using less)
      exact h.filter_mono nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [k, through_eval, hb, eq, mul_assoc] using
        mul_neg_of_pos_of_neg (show 0 < t from ht) prod
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (k t).atPt c := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [k,through_eval,hc,hb,mul_assoc,pow_two] using
      mul_pos (show 0 < t from ht) (sq_pos_of_ne_zero ori)
  obtain ⟨t,⟨x,y⟩,p,n⟩ :=
    (((ax.and ay).filter_mono nhdsWithin_le_nhds).and (pos.and neg)).exists
  exact ⟨_,x,y,p,n⟩

private theorem through_limit {α : Type} {μ : Filter α} (g : α → V3 → V3)
    (lim : ∀ x, Tendsto (fun t => g t x) μ (𝓝 x)) {a b : V3} (ab : b.1 ≠ a.1)
    (s : ℝ) :
    Tendsto (fun t => (through (g t a) (g t b) s).a) μ (𝓝 (through a b s).a) ∧
    Tendsto (fun t => (through (g t a) (g t b) s).b) μ (𝓝 (through a b s).b) ∧
    ∀ x, Tendsto (fun t => (through (g t a) (g t b) s).atPt (g t x)) μ
      (𝓝 ((through a b s).atPt x)) := by
  have hx := (lim b).fst_nhds.sub (lim a).fst_nhds
  have hy := (lim b).snd_nhds.fst_nhds.sub (lim a).snd_nhds.fst_nhds
  have hz := (lim b).snd_nhds.snd_nhds.sub (lim a).snd_nhds.snd_nhds
  have nz := sub_ne_zero.mpr ab
  refine ⟨(hz.neg.div hx nz).sub (hy.const_mul s),hx.const_mul s,?_⟩
  intro x
  simp only [through_eval,orient]
  exact (((lim x).snd_nhds.snd_nhds.sub (lim a).snd_nhds.snd_nhds).sub
      ((hz.div hx nz).mul ((lim x).fst_nhds.sub (lim a).fst_nhds))).add
    (((hx.mul ((lim x).snd_nhds.fst_nhds.sub (lim a).snd_nhds.fst_nhds)).sub
      (hy.mul ((lim x).fst_nhds.sub (lim a).fst_nhds))).const_mul s)

theorem edge_stable {a b c w : V3} (M : ℝ) (ab : b.1 ≠ a.1)
    (hb : b.2.2 = a.2.2) (hc : c.2.2 = a.2.2)
    (ori : orient a b c ≠ 0) (wc : w ∈ F)
    (hw : w.2.2 < a.2.2 ∨ w.2.2 = a.2.2 ∧ orient a b c * orient a b w < 0)
    {α : Type} {μ : Filter α} (g : α → V3 → V3)
    (lim : ∀ x, Tendsto (fun t => g t x) μ (𝓝 x)) :
    ∀ᶠ t in μ, FlatFace (g t '' F) → StrictEdge (g t '' F) (g t a) (g t b) →
      Screen M (g t '' F) (g t '' Rim a b c) := by
  obtain ⟨s,hx,hy,pos,neg⟩ := choose_tilt a b c w M hb hc ori hw
  obtain ⟨ax,ay,eval⟩ := through_limit g lim ab s
  have x := (ax.abs.const_mul (40*M)).eventually_lt tendsto_const_nhds hx
  have y := (ay.abs.const_mul (40*M)).eventually_lt tendsto_const_nhds hy
  have p := tendsto_const_nhds.eventually_lt (eval c) pos
  have n := (eval w).eventually_lt tendsto_const_nhds neg
  have ne := ((lim b).fst_nhds.sub (lim a).fst_nhds).eventually_ne (sub_ne_zero.mpr ab)
  filter_upwards [x,y,p,n,ne] with t tx ty tp tn nz
  intro flat edge
  have im : g t '' Rim a b c = Rim (g t a) (g t b) (g t c) := by simp [Rim]
  rw [im]
  exact through_screen flat edge (sub_ne_zero.mp nz) (Set.mem_image_of_mem _ wc)
    ⟨rfl,tx.le,ty.le⟩ tp tn

def Compatible (H : ℝ) (F R : Set V3) : Prop :=
  VertexOnly (High H F) R ∨
  ∃ a b c w : V3, R = Rim a b c ∧ b.1 ≠ a.1 ∧ orient a b c ≠ 0 ∧
    a ∈ F ∧ b ∈ F ∧ w ∈ F ∧
    (w.2.2 < a.2.2 ∨ w.2.2 = a.2.2 ∧ orient a b c * orient a b w < 0)

def KeptEdges (g : V3 → V3) (F R : Set V3) : Prop :=
  ∀ a ∈ F, a ∈ R → ∀ b ∈ F, b ∈ R → a ≠ b → StrictEdge (g '' F) (g a) (g b)

theorem Compatible.stable {H : ℝ} (h : Compatible H F R)
    (M : ℝ) (fin : F.Finite) (rin : R.Finite) (pop : F.Nonempty)
    (low : ∀ f ∈ F, f.2.2 ≤ H) (height : ∀ r ∈ R, r.2.2 = H)
    {α : Type} {μ : Filter α} (g : α → V3 → V3)
    (lim : ∀ x, Tendsto (fun t => g t x) μ (𝓝 x)) :
    ∀ᶠ t in μ, FlatFace (g t '' F) → KeptEdges (g t) F R →
      Screen M (g t '' F) (g t '' R) := by
  rcases h with one|⟨a,b,c,w,rfl,ab,ori,fa,fb,fw,side⟩
  · exact (one.stable M fin rin pop low height g lim).mono fun _ done _ _ => done
  have ra : a ∈ Rim a b c := by simp [Rim]
  have rb : b ∈ Rim a b c := by simp [Rim]
  have rc : c ∈ Rim a b c := by simp [Rim]
  have hb := (height _ rb).trans (height _ ra).symm
  have hc := (height _ rc).trans (height _ ra).symm
  filter_upwards [edge_stable M ab hb hc ori fw side g lim] with t h
  exact fun flat kept => h flat (kept a fa ra b fb rb (fun e => ab (congrArg Prod.fst e.symm)))

theorem separation_family {I J α : Type} [Finite I] [Finite J]
    {μ : Filter α} {H M : ℝ} (mp : 0 < M)
    (core : I → Set V3) (rim : J → Set V3)
    (fin : ∀ i, (core i).Finite) (rin : ∀ j, (rim j).Finite)
    (pop : ∀ i, (core i).Nonempty)
    (low : ∀ i, ∀ f ∈ core i, f.2.2 ≤ H) (height : ∀ j, ∀ r ∈ rim j, r.2.2 = H)
    (compat : ∀ i j, Compatible H (core i) (rim j))
    (g : α → V3 → V3) (lim : ∀ x, Tendsto (fun t => g t x) μ (𝓝 x)) :
    ∀ᶠ t in μ, ∀ i j, FlatFace (g t '' core i) → KeptEdges (g t) (core i) (rim j) →
      ∀ T, BoundedLift M (g t '' rim j) T → ∀ p : V3,
        Hull (· ∈ g t '' core i) p ∧ Hull (· ∈ T) p ↔
          Hull (fun x => x ∈ g t '' core i ∧ x ∈ T) p := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [(compat i j).stable M (fin i) (rin j) (pop i) (low i) (height j) g lim] with t h
  exact fun flat edges _ lift p => (h flat edges).proper mp lift p

def Drifting (lo hi : ℝ) (R T : Set V3) : Prop :=
  ∀ x ∈ T, x ∈ R ∨ ∃ r v : V3, ∃ t : ℝ,
    Hull (· ∈ R) r ∧ x = r + t • v ∧ 0 < t ∧ 0 < v.2.2 ∧
    lo*v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ hi*v.2.2

def driftPlane (s : ℝ) : Form := ⟨0,1,-s,0⟩

private theorem hull_lt {A B : Set V3} (l : Form)
    (strict : ∀ a ∈ A, ∀ b ∈ B, l.atPt a < l.atPt b)
    {x y : V3} (hx : Hull (· ∈ A) x) (hy : Hull (· ∈ B) y) :
    l.atPt x < l.atPt y := by
  induction hx with
  | @vertex a h =>
    induction hy with
    | vertex hb => exact strict _ h _ hb
    | between t ht top _ _ u v =>
      rw [affine]
      linarith only [mul_lt_mul_of_pos_left u (sub_pos.mpr top), mul_lt_mul_of_pos_left v ht]
  | between t ht top _ _ u v =>
    rw [affine]
    linarith only [mul_lt_mul_of_pos_left u (sub_pos.mpr top), mul_lt_mul_of_pos_left v ht]

private theorem drift_eval (x v : V3) (s t : ℝ) :
    (driftPlane s).atPt (x + t • v) = (driftPlane s).atPt x + t*(v.2.1-s*v.2.2) := by
  simp only [driftPlane,Form.atPt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem drift_separated {lo hi lo' hi' s : ℝ} {R' T' : Set V3}
    (A : Drifting lo hi R T) (B : Drifting lo' hi' R' T')
    (ahi : hi ≤ s) (blo : s ≤ lo')
    (strict : ∀ a ∈ R, ∀ b ∈ R', (driftPlane s).atPt a < (driftPlane s).atPt b)
    {x y : V3} (hx : Hull (· ∈ T) x) (hy : Hull (· ∈ T') y) :
    (driftPlane s).atPt x < (driftPlane s).atPt y := by
  apply hull_lt _ _ hx hy
  intro a ha b hb
  have aw : ∃ r, Hull (· ∈ R) r ∧ (driftPlane s).atPt a ≤ (driftPlane s).atPt r := by
    rcases A _ ha with rt|⟨r,v,t,hr,rfl,tp,vp,_,up⟩
    · exact ⟨_,.vertex rt,le_rfl⟩
    · refine ⟨r,hr,?_⟩
      rw [drift_eval]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos tp.le
        (sub_nonpos.mpr (up.trans (mul_le_mul_of_nonneg_right ahi vp.le))))
  have bw : ∃ r, Hull (· ∈ R') r ∧ (driftPlane s).atPt r ≤ (driftPlane s).atPt b := by
    rcases B _ hb with rt|⟨r,v,t,hr,rfl,tp,vp,low,_⟩
    · exact ⟨_,.vertex rt,le_rfl⟩
    · refine ⟨r,hr,?_⟩
      rw [drift_eval]
      exact le_add_of_nonneg_right (mul_nonneg tp.le
        (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right blo vp.le).trans low)))
  obtain ⟨r,hr,ac⟩ := aw
  obtain ⟨r',hr',bc⟩ := bw
  exact ac.trans_lt ((hull_lt _ strict hr hr').trans_le bc)

theorem drift_family {J α : Type} [Finite J] [LinearOrder J] {μ : Filter α}
    {H : ℝ} (rim : J → Set V3) (lo hi : J → ℝ)
    (rin : ∀ j, (rim j).Finite) (height : ∀ j, ∀ p ∈ rim j, p.2.2 = H)
    (positions : ∀ i j, i < j → ∀ a ∈ rim i, ∀ b ∈ rim j, a.2.1 < b.2.1)
    (speeds : ∀ i j, i < j → hi i ≤ lo j)
    (g : α → V3 → V3) (lim : ∀ x, Tendsto (fun t => g t x) μ (𝓝 x)) :
    ∀ᶠ t in μ, ∀ i j, i < j → ∀ A B,
      Drifting (lo i) (hi i) (g t '' rim i) A →
      Drifting (lo j) (hi j) (g t '' rim j) B →
      ∀ p, Hull (· ∈ A) p → Hull (· ∈ B) p → False := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases ij : i < j
  · let l := driftPlane (hi i)
    have cont : Continuous l.atPt := by unfold Form.atPt; fun_prop
    have ord : ∀ᶠ t in μ, ∀ a ∈ rim i, ∀ b ∈ rim j, l.atPt (g t a) < l.atPt (g t b) := by
      refine (rin i).eventually_all.mpr fun a ha => (rin j).eventually_all.mpr fun b hb => ?_
      have ref : l.atPt a < l.atPt b := by
        simp only [l,driftPlane,Form.atPt]
        linarith only [positions i j ij a ha b hb,
          congrArg (fun z => hi i*z) ((height i a ha).trans (height j b hb).symm)]
      exact (cont.continuousAt.tendsto.comp (lim a)).eventually_lt
        (cont.continuousAt.tendsto.comp (lim b)) ref
    filter_upwards [ord] with t h
    intro _ _ _ A B p hp hq
    apply lt_irrefl ((driftPlane (hi i)).atPt p)
    refine drift_separated A B le_rfl (speeds i j ij) ?_ hp hq
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact h a ha b hb
  · exact Eventually.of_forall (fun _ h => False.elim (ij h))

end VertexDecision.Separation

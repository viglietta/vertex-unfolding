import VertexDecision.Cell

noncomputable section
namespace VertexDecision.Cell
open Flare Flare.Plane Filter Topology

def flatten (d : ℝ) (p : V2) : V2 := (p.1, d*p.2)
def dual (d : ℝ) (n : V2) : V2 := (d*n.1, n.2)

variable {S : Set V2} {p q a b u v n m : V2} {ε d : ℝ}

theorem flatten_injective (hd : d ≠ 0) : Function.Injective (flatten d) := by
  intro a b eq
  have first := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  exact Prod.ext first (mul_left_cancel₀ hd second)

theorem turn_flatten (d : ℝ) (a b c : V2) :
    turn (flatten d a) (flatten d b) (flatten d c) = d * turn a b c := by
  simp [turn,flatten,det]
  ring

theorem Fan.flattened {c : V2} (fan : Fan p a b c) (hd : 0 < d) :
    Fan (flatten d p) (flatten d a) (flatten d b) (flatten d c) := by
  simp only [Fan,turn_flatten]
  exact ⟨mul_pos hd fan.1,mul_pos hd fan.2.1,mul_pos hd fan.2.2⟩

theorem Along.flattened (edge : Along p a u) (d : ℝ) :
    Along (flatten d p) (flatten d a) (flatten d u) := by
  obtain ⟨r,lo,hi,rfl⟩ := edge
  exact ⟨r,lo,hi,by ext <;> simp [flatten]; ring⟩

theorem dual_score (d : ℝ) (n x : V2) : dot2 (dual d n) (flatten d x) = d * dot2 n x := by
  simp [dual,flatten,dot2]
  ring

theorem Support.flattened (h : Support S p n) (hd : 0 < d) :
    Support (flatten d '' S) (flatten d p) (dual d n) := by
  refine ⟨Set.mem_image_of_mem _ h.1,?_,?_⟩
  · intro eq
    have x : d*n.1 = 0 := congrArg Prod.fst eq
    have snd := congrArg Prod.snd eq
    exact h.2.1 (Prod.ext ((mul_eq_zero.mp x).resolve_left hd.ne') snd)
  · rintro y ⟨x,hx,rfl⟩
    rw [dual_score,dual_score]
    exact mul_le_mul_of_nonneg_left (h.2.2 x hx) hd.le

theorem Edge.flattened (h : Edge S p q n) (hd : 0 < d) :
    Edge (flatten d '' S) (flatten d p) (flatten d q) (dual d n) := by
  refine ⟨h.1.flattened hd,Set.mem_image_of_mem _ h.2.1,h.2.2.1,?_⟩
  rw [dual_score,dual_score,h.2.2.2]

theorem Exposed.flattened (h : Exposed S) (hd : 0 < d) : Exposed (flatten d '' S) := by
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨w,s,strict⟩ := h x hx
  refine ⟨dual d w,s.flattened hd,?_⟩
  rintro z ⟨p,hp,rfl⟩ ne
  rw [dual_score,dual_score]
  exact mul_lt_mul_of_pos_left (strict p hp (fun k => ne (congrArg _ k))) hd

theorem Extreme.flattened (h : Extreme S p) (d : ℝ) :
    Extreme (flatten d '' S) (flatten d p) := by
  refine ⟨Set.mem_image_of_mem _ h.1,?_⟩
  rcases h.2 with max | min
  · left
    rintro y ⟨x,hx,rfl⟩
    exact max x hx
  · right
    rintro y ⟨x,hx,rfl⟩
    exact min x hx

theorem finite_width (fin : S.Finite) (inj : Set.InjOn Prod.fst S) (eps : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝 0, Narrow (flatten d '' S) ε := by
  have localTest : ∀ᶠ d : ℝ in 𝓝 0, ∀ a ∈ S, ∀ b ∈ S,
      |d*a.2-d*b.2| ≤ ε * |a.1-b.1| := by
    refine (eventually_all_finite fin).mpr ?_
    intro a ha
    refine (eventually_all_finite fin).mpr ?_
    intro b hb
    by_cases same : a = b
    · subst b
      simp
    have dx : a.1 ≠ b.1 := fun eq => same (inj ha hb eq)
    have lower := mul_pos eps (abs_pos.mpr (sub_ne_zero.mpr dx))
    have cont : Continuous (fun d : ℝ => |d*a.2-d*b.2|) := by fun_prop
    exact (cont.continuousAt.eventually_lt continuous_const.continuousAt
      (show |(0:ℝ)*a.2-0*b.2| < ε * |a.1-b.1| by simpa using lower)).mono
      (fun _ hh => hh.le)
  apply localTest.mono
  rintro d hd x ⟨a,ha,rfl⟩ y ⟨b,hb,rfl⟩
  exact hd a ha b hb

theorem explicit_width {g D : ℝ} (gap : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → g ≤ |a.1-b.1|)
    (span : ∀ a ∈ S, ∀ b ∈ S, |a.2-b.2| ≤ D) (ep : 0 ≤ ε) (pos : 0 ≤ d)
    (size : d*D ≤ ε*g) : Narrow (flatten d '' S) ε := by
  rintro x ⟨a,ha,rfl⟩ y ⟨b,hb,rfl⟩
  by_cases same : a = b
  · subst b
    simp
  change |d*a.2-d*b.2| ≤ ε * |a.1-b.1|
  rw [← mul_sub,abs_mul,abs_of_nonneg pos]
  exact (mul_le_mul_of_nonneg_left (span _ ha _ hb) pos).trans
    (size.trans (mul_le_mul_of_nonneg_left (gap _ ha _ hb same) ep))

theorem uniform_supports {I : Type} [Finite I] (sets : I → Set V2)
    (a b c n : I → V2) (fin : ∀ i, (sets i).Finite)
    (inj : ∀ i, Set.InjOn Prod.fst (sets i))
    (ext : ∀ i, Extreme (sets i) (a i)) (edge : ∀ i, Edge (sets i) (b i) (c i) (n i))
    (eps : 0 < ε) (small : ε ≤ 1/2) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ →
      ∀ i, Almost (flatten d '' sets i) (flatten d (a i)) (flatten d (b i)) (3*ε) := by
  have test : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, Narrow (flatten t '' sets i) ε :=
    eventually_all.mpr (fun i => finite_width (fin i) (inj i) eps)
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp test
  refine ⟨r,hr,?_⟩
  intro t ht lt i
  have ball : t ∈ Metric.ball (0:ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using lt
  have thin : ∀ j, Narrow (flatten t '' sets j) ε := inside ball
  exact upper_supports ((ext i).flattened t) (thin i) ((edge i).flattened ht) eps.le small

def Above (S : Set V2) (p n : V2) :=
  p ∈ S ∧ ∀ z ∈ S, z ≠ p → dot2 n z < dot2 n p

theorem Above.support (h : Above S p n) (hq : q ∈ S) (diff : q ≠ p) : Support S p n := by
  refine ⟨h.1,?_,?_⟩
  · intro eq
    have k := h.2 q hq diff
    rw [eq] at k
    simp [dot2] at k
  · intro z hz
    by_cases same : z = p
    · rw [same]
    · exact (h.2 z hz same).le

theorem Along.strict (h : Along p a u) (first : dot2 n p < dot2 n q)
    (last : dot2 n a ≤ dot2 n q) : dot2 n u < dot2 n q := by
  obtain ⟨r,lo,hi,rfl⟩ := h
  have eq : dot2 n (p + r • (a-p)) = (1-r)*dot2 n p + r*dot2 n a := by
    simp [dot2]
    ring
  rw [eq]
  linarith only [mul_lt_mul_of_pos_left first (sub_pos.mpr hi),
    mul_le_mul_of_nonneg_left last lo.le]

def right (x y : V2) : V2 := (y.2-x.2,x.1-y.1)

theorem right_score (a b p : V2) : dot2 (right a b) a - dot2 (right a b) p = turn a b p := by
  simp [dot2,right,turn,det]
  ring

theorem Along.equal_score (h : Along p a u) (tie : dot2 n p = dot2 n a) :
    dot2 n u = dot2 n p := by
  have bounds := h.score n tie.ge
  exact bounds.2.antisymm (tie.trans_le bounds.1)

theorem expose_endpoint (h : Along p a u) (k : Along p b v)
    (support : Support (Cut S p u v) u n)
    (strict : ∀ z ∈ S, z ≠ p → dot2 n z < dot2 n u)
    (tie : dot2 m p = dot2 m a)
    (low : dot2 m b < dot2 m p)
    (rest : ∀ z ∈ S, dot2 m z ≤ dot2 m p) :
    Above (Cut S p u v) u (n+m) := by
  have eq : dot2 m u = dot2 m p := h.equal_score tie
  have add (w : V2) : dot2 (n+m) w = dot2 n w + dot2 m w := by simp [dot2]; ring
  refine ⟨support.1,?_⟩
  intro z hz ne
  rw [add,add,eq]
  have up := support.2.2 z hz
  simp only [Cut,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff] at hz
  rcases hz with bad|rfl|⟨zs,zp⟩
  · exact (ne bad).elim
  · exact add_lt_add_of_le_of_lt up (k.reverse.strict low le_rfl)
  · exact add_lt_add_of_lt_of_le (strict z zs zp) (rest z zs)

theorem Exposed.cut (h : Exposed S) (hp : p ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (pos : 0 < turn p a b)
    (sector : ∀ z ∈ S, 0 ≤ turn p a z ∧ 0 ≤ turn p z b)
    (hu : Along p a u) (hv : Along p b v) : Exposed (Cut S p u v) := by
  have corner := corner_of_sector h hp ha hb pos sector
  obtain ⟨d,du,dv,_,strict⟩ := corner.exposed_cut hu hv pos
  have uv : u ≠ v := by
    have t := (corner.chord hu hv pos).1
    rintro rfl
    simp [turn,det] at t
  intro z hz
  have mem := hz
  simp only [Cut,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff] at hz
  rcases hz with eq|eq|⟨zs,zp⟩
  · subst z
    have e : Above (Cut S p u v) u (d + right p a) := by
      apply expose_endpoint hu hv du strict
      · simp [dot2,right]
        ring
      · linarith only [right_score p a b,pos]
      · intro w hw
        linarith only [right_score p a w,(sector w hw).1]
    exact ⟨_,e.support dv.1 uv.symm,e.2⟩
  · subst z
    have e : Above (Cut S p u v) v (d + -right p b) := by
      have same : Cut S p v u = Cut S p u v := by ext; simp [Cut,or_left_comm]
      rw [← same]
      rw [← same] at dv
      apply expose_endpoint hv hu dv
      · intro w hw wp
        exact (strict w hw wp).trans_le (dv.2.2 u (by simp [Cut]))
      · simp [dot2,right]
        ring
      · have rev : turn p b a = -turn p a b := by simp [turn,det]; ring
        have k := right_score p b a
        simp [dot2] at k ⊢
        linarith only [k,rev,pos]
      · intro w hw
        have rev : turn p b w = -turn p w b := by simp [turn,det]; ring
        have k := right_score p b w
        simp [dot2] at k ⊢
        linarith only [k,rev,(sector w hw).2]
    exact ⟨_,e.support du.1 uv,e.2⟩
  · obtain ⟨m,s,e⟩ := h z zs
    have strictOld : Above (Cut S p u v) z m := by
      refine ⟨mem,?_⟩
      intro w hw ne
      simp only [Cut,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff] at hw
      rcases hw with rfl|rfl|⟨old,_⟩
      · exact hu.strict (e p hp (Ne.symm zp)) (s.2.2 a ha)
      · exact hv.strict (e p hp (Ne.symm zp)) (s.2.2 b hb)
      · exact e _ old ne
    by_cases eq : u = z
    · exact ⟨m,strictOld.support dv.1 (eq ▸ uv.symm),strictOld.2⟩
    · exact ⟨m,strictOld.support du.1 eq,strictOld.2⟩

theorem rational_threshold {I : Type} [Finite I] (test : I → ℝ → Prop)
    (good : ∀ i, ∀ᶠ d in 𝓝 (0:ℝ), test i d) :
    ∃ q : ℚ, 0 < q ∧ ∀ x : ℝ, 0 ≤ x → x ≤ q → ∀ i, test i x := by
  have h : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i, test i d := eventually_all.mpr good
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn hr
  refine ⟨q,by exact_mod_cast lo,?_⟩
  intro x hx bound
  apply sub
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hx] using bound.trans_lt hi

def value (s : Finset ℕ) (a : ℕ → ℤ) (t : ℝ) : ℝ := ∑ i ∈ s, (a i : ℝ)*t^i

theorem remainder (s : Finset ℕ) (a : ℕ → ℤ) (k : ℕ) (hd : 0 < d)
    (small : d ≤ 1) (first : k ∈ s) (least : ∀ i ∈ s, k ≤ i)
    {B : ℝ} (bp : 0 ≤ B) (bound : ∀ i ∈ s, |(a i : ℝ)| ≤ B) :
    |value s a d - (a k : ℝ)*d^k| ≤ (s.card * B * d) * d^k := by
  unfold value
  rw [← Finset.add_sum_erase s _ first,add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ s.erase k, B*d^(k+1) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
      have lower : k+1 ≤ i := Nat.succ_le_of_lt ((least i mem).lt_of_ne (Ne.symm ne))
      rw [abs_mul,abs_of_pos (pow_pos hd i)]
      exact mul_le_mul (bound i mem) (pow_le_pow_of_le_one hd.le small lower)
        (pow_nonneg hd.le i) bp
    _ ≤ (s.card * B * d) * d^k := by
      rw [Finset.sum_const,nsmul_eq_mul,pow_succ]
      have size : ((s.erase k).card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_erase_le
      calc
        _ ≤ (s.card : ℝ) * (B*(d^k*d)) :=
          mul_le_mul_of_nonneg_right size (by positivity)
        _ = _ := by ring

def dyadic (m b : ℕ) : ℚ := ((2:ℚ)^(m+b+1))⁻¹

theorem dyadic_pos (m b : ℕ) : 0 < dyadic m b := by unfold dyadic; positivity

theorem decisive (s : Finset ℕ) (a : ℕ → ℤ) (k m b : ℕ)
    (first : k ∈ s) (least : ∀ i ∈ s, k ≤ i)
    (terms : s.card ≤ 2^m) (bound : ∀ i ∈ s, |a i| ≤ (2:ℤ)^b)
    (hd : 0 < d) (hdq : d ≤ (dyadic m b : ℝ)) :
    (0 < a k → 0 < value s a d) ∧ (a k < 0 → value s a d < 0) := by
  have coe : (dyadic m b : ℝ) = ((2:ℝ)^(m+b+1))⁻¹ := by simp [dyadic]
  rw [coe] at hdq
  have size : (s.card : ℝ) ≤ (2:ℝ)^m := by exact_mod_cast terms
  have coeff (i : ℕ) (hi : i ∈ s) : |(a i : ℝ)| ≤ (2:ℝ)^b := by
    exact_mod_cast bound i hi
  have small : d ≤ 1 := hdq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have money : (s.card : ℝ) * 2^b * d ≤ 1/2 := by
    calc
      _ ≤ 2^m * 2^b * ((2:ℝ)^(m+b+1))⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_right size (by positivity)) hdq hd.le (by positivity)
      _ = _ := by rw [pow_succ,pow_add]; field_simp
  have err := (remainder s a k hd small first least (by positivity) coeff).trans
    (mul_le_mul_of_nonneg_right money (pow_nonneg hd.le k))
  obtain ⟨lo,hi⟩ := abs_le.mp err
  have pos := pow_pos hd k
  constructor
  · intro yes
    have hs : 1 ≤ (a k : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ a k by omega)
    linarith only [lo,pos,mul_le_mul_of_nonneg_right hs pos.le]
  · intro no
    have hs : (a k : ℝ) ≤ -1 := by exact_mod_cast (show a k ≤ (-1:ℤ) by omega)
    linarith only [hi,pos,mul_le_mul_of_nonneg_right hs pos.le]

theorem Support.remains (h : Support S q n) (corner : Corner S p a b)
    (hp : p ∈ S) (diff : q ≠ p) (hu : Along p a u) (hv : Along p b v) :
    Support (Cut S p u v) q n := by
  have edge (t w : V2) (ht : t ∈ S) (hw : Along p t w) : dot2 n w ≤ dot2 n q := by
    rcases le_total (dot2 n t) (dot2 n p) with le|ge
    · exact (hw.score n le).2.trans (h.2.2 p hp)
    · exact (hw.reverse.score n ge).2.trans (h.2.2 t ht)
  refine ⟨by simp [Cut,h.1,diff],h.2.1,?_⟩
  intro z hz
  simp only [Cut,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|⟨old,_⟩
  · exact edge a _ corner.1 hu
  · exact edge b _ corner.2.1 hv
  · exact h.2.2 _ old

theorem Almost.after_clip (h : Almost S p q ε) (corner : Corner S p a b)
    (diff : q ≠ p) (hu : Along p a u) (hv : Along p b v) :
    ∃ r ∈ ({u,v} : Set V2), Almost (Cut S p u v) r q ε := by
  obtain ⟨s,t,lo,hi,estimate⟩ := h
  obtain ⟨r,rm,w⟩ := corner.after_clip hu hv lo
  exact ⟨r,rm,s,t,w,hi.remains corner lo.1 diff hu hv,estimate⟩

theorem Opposite.after_clip (h : Opposite S p q) (corner : Corner S p a b)
    (diff : q ≠ p) (hu : Along p a u) (hv : Along p b v) :
    ∃ r ∈ ({u,v} : Set V2), Opposite (Cut S p u v) r q := by
  obtain ⟨s,lo,hi⟩ := h
  obtain ⟨r,rm,w⟩ := corner.after_clip hu hv lo
  exact ⟨r,rm,s,w,hi.remains corner lo.1 diff hu hv⟩

theorem Almost.reverse (h : Almost S p q ε) : Almost S q p ε := by
  obtain ⟨s,t,lo,hi,h₁,h₂⟩ := h
  refine ⟨t,s,hi,lo,?_⟩
  have e : dot2 t s = dot2 s t := by unfold dot2; ring
  have f : det t s = -det s t := by unfold det; ring
  rw [e,f,abs_neg]
  exact ⟨h₁,h₂⟩

theorem Opposite.almost (h : Opposite S p q) (he : 0 ≤ ε) :
    Almost S p q ε := by
  obtain ⟨s,lo,hi⟩ := h
  have z : 0 < s.1^2+s.2^2 := by
    by_cases n : s.1 = 0
    · have k : s.2 ≠ 0 := fun bad => lo.2.1 (Prod.ext n bad)
      exact add_pos_of_nonneg_of_pos (_root_.sq_nonneg _) (_root_.sq_pos_of_ne_zero k)
    · exact add_pos_of_pos_of_nonneg (_root_.sq_pos_of_ne_zero n) (_root_.sq_nonneg _)
  have e : dot2 s (-s) = -(s.1^2+s.2^2) := by simp [dot2]; ring
  have f : det s (-s) = 0 := by simp [det]; ring
  refine ⟨s,-s,lo,hi,?_,?_⟩
  · rw [e]
    exact neg_neg_of_pos z
  · rw [f,abs_zero,e,neg_neg]
    exact mul_nonneg he z.le

end VertexDecision.Cell

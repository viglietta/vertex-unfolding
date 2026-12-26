import VertexDecision.SlotRates

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Plane Filter _root_.Topology

variable {W : Type}

def code (k : ℕ) (b i : Bool) : ℤ :=
  let z := (2:ℤ)*k+1
  if b then (if i then -z else -2*z) else (if i then 2*z else z)

theorem code_unique {k l : ℕ} {b i c j : Bool} (h : code k b i = code l c j) :
    k=l ∧ b=c ∧ i=j := by
  cases b <;> cases i <;> cases c <;> cases j <;> simp [code] at h ⊢ <;> omega

theorem code_ne (k : ℕ) (b i : Bool) : code k b i ≠ 0 := by
  cases b <;> cases i <;> simp [code] <;> omega

def velocity (C : Frame) (α : ℝ) (b i : Bool) :=
  (code 0 b i:ℝ)*α*C.span.1 - C.speed.1

def acceleration (C : Frame) (α : ℝ) (b i : Bool) :=
  if i=b then (0:ℝ) else (if b then -1 else 1)*α^2*C.span.1

def velocityY (C : Frame) (α : ℝ) (b : Bool) :=
  (if b then -1 else 1)*α*C.span.2 - C.speed.2

def accelerationY (C : Frame) (α : ℝ) (b i : Bool) :=
  if i=b then (0:ℝ) else (if b then -1 else 1)*α^2*C.span.2

theorem locate (C : Frame) (α h : ℝ) (b i : Bool) :
    (C.plan (slotPoint b i α h 0)).1 =
      (if b then C.q.1 else C.p.1) + velocity C α b b * h + acceleration C α b i * h^2 := by
  cases b <;> cases i <;>
    simp [slotPoint,velocity,acceleration,code,bend,tick,bulge,Frame.plan,Frame.span] <;> ring

theorem locateY (C : Frame) (α h : ℝ) (b i : Bool) :
    (C.plan (slotPoint b i α h 0)).2 =
      (if b then C.q.2 else C.p.2) + velocityY C α b * h + accelerationY C α b i * h^2 := by
  cases b <;> cases i <;>
    simp [slotPoint,velocityY,accelerationY,bend,tick,bulge,Frame.plan,Frame.span] <;> ring

theorem quadratic {x y a b c d : ℝ} (q : a ≠ b ∨ c ≠ d) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, x+a*h+c*h^2 ≠ y+b*h+d*h^2 := by
  by_cases e : x=y
  · subst y
    by_cases f : a=b
    · have ne := q.resolve_left (not_not.mpr f)
      subst b
      filter_upwards [self_mem_nhdsWithin] with t p k
      exact ne (mul_right_cancel₀ (pow_ne_zero 2 (show 0 < t from p).ne') (add_left_cancel k))
    have v : Continuous (fun t : ℝ => a+c*t-(b+d*t)) := by fun_prop
    have l := v.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa using sub_ne_zero.mpr f)
    filter_upwards [l.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t p s k
    apply p
    apply mul_right_cancel₀ (show 0 < t from s).ne'
    linear_combination k
  · have v : Continuous (fun t : ℝ => x+a*t+c*t^2-(y+b*t+d*t^2)) := by fun_prop
    have l := v.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa using sub_ne_zero.mpr e)
    exact (l.filter_mono nhdsWithin_le_nhds).mono (fun _ h => sub_ne_zero.mp h)

def slopeAt (C : Frame) (α : ℝ) (k : ℕ) (t : ℝ) := α + (2*(k:ℝ)+1)/C.span.1*t

theorem changed (C : Frame) (ne : C.span.1 ≠ 0) (α : ℝ) (b i : Bool) (k : ℕ) (t : ℝ) :
    velocity C (slopeAt C α k t) b i = velocity C α b i + code k b i*t := by
  cases b <;> cases i <;> simp [velocity,slopeAt,code] <;> field_simp <;> ring

theorem perturbed {x y a b : ℝ} (q : a ≠ b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + a*t ≠ y + b*t := by
  by_cases e : x=y
  · subst y
    filter_upwards [self_mem_nhdsWithin] with t p
    exact fun k => q (mul_right_cancel₀ (show 0 < t from p).ne' (add_left_cancel k))
  · have c : Continuous (fun t : ℝ => x+a*t-(y+b*t)) := by fun_prop
    have l := c.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa using sub_ne_zero.mpr e)
    exact (l.filter_mono nhdsWithin_le_nhds).mono (fun _ h => sub_ne_zero.mp h)

structure Varied (C : W → Frame) (α : W → ℝ) : Prop where
  move : ∀ w b i, velocity (C w) (α w) b i ≠ 0
  different : Function.Injective (fun p : W × Bool × Bool => velocity (C p.1) (α p.1) p.2.1 p.2.2)

variable [Fintype W] {C : W → Frame} {α : W → ℝ} {ε : ℝ}

theorem varied (p : 0 < ε) (g : ∀ w, (C w).Good) (ne : ∀ w, (C w).span.1 ≠ 0)
    (r : ∀ w, ScalarQ (C w).span.1) :
    ∃ α : W → ℝ, (∀ w, ScalarQ (α w)) ∧ (∀ w, (C w).Regular ε (α w)) ∧ Varied C α := by
  choose a q k using fun w => (g w).regular p
  let rank (w : W) := (Fintype.equivFin W w).val
  let f (t : ℝ) (w : W) := slopeAt (C w) (a w) (rank w) t
  have hold : ∀ᶠ t : ℝ in 𝓝 0, ∀ w, (C w).Regular ε (f t w) := by
    refine eventually_all.mpr fun w => ?_
    have c : Continuous (fun t => f t w * (C w).length) := by unfold f slopeAt; fun_prop
    have e : f 0 w = a w := by simp [f,slopeAt]
    exact (c.continuousAt.eventually (lt_mem_nhds
      (show 2*ε < f 0 w * (C w).length by rw [e]; exact (k w).1))).and
      (c.continuousAt.eventually (gt_mem_nhds
      (show f 0 w * (C w).length < 3*ε by rw [e]; exact (k w).2)))
  have move : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ w b i, velocity (C w) (f t w) b i ≠ 0 := by
    refine eventually_all.mpr fun w => eventually_all.mpr fun b => eventually_all.mpr fun i => ?_
    have u : (code (rank w) b i : ℝ) ≠ 0 := by exact_mod_cast code_ne _ _ _
    simpa [f,changed _ (ne w)] using perturbed (x := velocity (C w) (a w) b i) (y := 0) u
  have inj : ∀ᶠ t : ℝ in 𝓝[>] 0, Function.Injective (fun z : W × Bool × Bool =>
      velocity (C z.1) (f t z.1) z.2.1 z.2.2) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    rcases x with ⟨w,b,i⟩
    rcases y with ⟨v,c,j⟩
    by_cases e : (w,b,i) = (v,c,j)
    · exact Eventually.of_forall fun _ _ => e
    have z : (code (rank w) b i : ℝ) ≠ (code (rank v) c j : ℝ) := by
      intro m
      obtain ⟨d,rfl,rfl⟩ := code_unique (show code (rank w) b i = code (rank v) c j by exact_mod_cast m)
      exact e (Prod.ext ((Fintype.equivFin W).injective (Fin.ext d)) rfl)
    filter_upwards [perturbed (x := velocity (C w) (a w) b i)
      (y := velocity (C v) (a v) c j) z] with t d h
    exact (d (by simpa only [f,changed _ (ne w),changed _ (ne v)] using h)).elim
  obtain ⟨t,_,qt,l,m,n⟩ := Pins.positive_rat
    ((hold.filter_mono nhdsWithin_le_nhds).and (move.and inj))
  exact ⟨f t,fun w => (q w).add ((((ScalarQ.two.mul (ScalarQ.nat (rank w))).add
    ScalarQ.one).div (r w)).mul qt),l,m,n⟩

theorem Varied.avoid (g : Varied C α) {J : Type} [Finite J] (v : J → ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ w b i j, ((C w).plan (slotPoint b i (α w) h 0)).1 ≠ v j := by
  refine eventually_all.mpr fun w => eventually_all.mpr fun b =>
    eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  simpa [locate] using quadratic (x := if b then (C w).q.1 else (C w).p.1)
    (y := v j) (c := acceleration (C w) (α w) b i) (d := 0) (.inl (g.move w b b))

theorem Varied.separate (g : Varied C α) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Function.Injective (fun z : W × Bool × Bool =>
      ((C z.1).plan (slotPoint z.2.1 z.2.2 (α z.1) h 0)).1) := by
  refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
  by_cases e : x=y
  · exact Eventually.of_forall fun _ _ => e
  rcases x with ⟨w,b,i⟩
  rcases y with ⟨v,c,j⟩
  have z : velocity (C w) (α w) b b ≠ velocity (C v) (α v) c c ∨
      acceleration (C w) (α w) b i ≠ acceleration (C v) (α v) c j := by
    by_cases a : (w,b,b) = (v,c,c)
    · obtain ⟨rfl,rfl⟩ : w=v ∧ b=c := ⟨congrArg Prod.fst a,congrArg (fun z => z.2.1) a⟩
      have ne := g.different.ne (show (w,false,false) ≠ (w,false,true) by simp)
      change velocity (C w) (α w) false false ≠ velocity (C w) (α w) false true at ne
      have p : α w ≠ 0 := fun eq => ne (by simp [velocity,eq])
      have q : (C w).span.1 ≠ 0 := fun eq => ne (by simp [velocity,eq])
      right
      cases b <;> cases i <;> cases j <;> simp [acceleration,p,q] at e ⊢
    have l := g.different.ne a
    exact .inl l
  filter_upwards [quadratic (x := if b then (C w).q.1 else (C w).p.1)
    (y := if c then (C v).q.1 else (C v).p.1) z] with h d k
  exact (d (by simpa only [locate] using k)).elim

end VertexDecision.Cap.WallLine

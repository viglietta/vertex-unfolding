module

public import ConvexUnfolding.Polyhedron.DyadicBounds

/-!
# Verified literal analytic-bound evaluator

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

This is the AnalyticBound arithmetic recursion, including exactly its
integer exponents and domain shrink. The output contains data only. Soundness
is proved structurally from the literal arithmetic expression; no correctness
field, derivative bound, or denominator safety assumption is accepted.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.AnalyticCircuit
open Lean.Grind
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)

structure Majorants where
  value : Option Nat
  first : Option Nat
  second : Option Nat
  deriving Repr, DecidableEq

structure Annotation where
  jet : Jet
  bounds : Majorants
  domain : Nat
  deriving Repr

def Majorants.add (a b : Majorants) : Majorants :=
  ⟨esum a.value b.value,esum a.first b.first,esum a.second b.second⟩

def Majorants.mul (a b : Majorants) : Majorants :=
  ⟨eprod a.value b.value,
   esum (eprod a.first b.value) (eprod a.value b.first),
   esum3 (eprod a.second b.value) (eprod (some 1) (eprod a.first b.first))
     (eprod a.value b.second)⟩

def Majorants.inv (a : Majorants) (m : Nat) : Majorants :=
  ⟨some m,eprod a.first (some (2*m)),
   esum (eprod (some 1) (eprod a.first (eprod a.first (some (3*m)))))
     (eprod a.second (some (2*m)))⟩

def signDomain (a : Annotation) : Nat :=
  match a.bounds.first with
  | none => a.domain
  | some d => max a.domain (reciprocalExponent a.jet.value+d+2)

def Annotation.constant (q : Rat) : Annotation :=
  ⟨Jet.constant q,⟨magnitudeExponent q,none,none⟩,0⟩

def Annotation.parameter : Annotation := ⟨Jet.parameter,⟨some 0,some 0,none⟩,0⟩
def Annotation.neg (a : Annotation) : Annotation := ⟨a.jet.neg,a.bounds,a.domain⟩
def Annotation.add (a b : Annotation) : Annotation :=
  ⟨a.jet.add b.jet,a.bounds.add b.bounds,max a.domain b.domain⟩
def Annotation.mul (a b : Annotation) : Annotation :=
  ⟨a.jet.mul b.jet,a.bounds.mul b.bounds,max a.domain b.domain⟩
def Annotation.inv (a : Annotation) : Annotation :=
  ⟨a.jet.inv,a.bounds.inv (reciprocalExponent a.jet.value+1),signDomain a⟩

/-- The only failure is an inverse whose actual zero-reference denominator vanishes. -/
def annotate : Expr → Option Annotation
  | .const q => some (Annotation.constant q)
  | .param => some Annotation.parameter
  | .neg a => do return (← annotate a).neg
  | .add a b => do return (← annotate a).add (← annotate b)
  | .mul a b => do return (← annotate a).mul (← annotate b)
  | .inv a => do
      let r ← annotate a
      if r.jet.value=0 then none else some r.inv

def InDomain (k : Nat) (u : Rat) : Prop := 0≤u ∧ u≤radius k

theorem domain_zero (k : Nat) : InDomain k 0 := ⟨Rat.le_refl,radius_nonneg k⟩

theorem domain_restrict (a b : Nat) (h : a≤b) (u : Rat) (hu : InDomain b u) :
    InDomain a u := ⟨hu.1,Rat.le_trans hu.2 (radius_mono a b h)⟩

def HasBounds (a : Table) (b : Majorants) : Prop :=
  TableBound a (val b.value) (val b.first) (val b.second)

/-- Specification of the OUTPUT, later established for every successful run. -/
def Sound (e : Expr) (a : Annotation) : Prop :=
  e.jet=some a.jet ∧
  ∀ x y z, InDomain a.domain x → InDomain a.domain y → InDomain a.domain z →
    ∃ t, e.table x y z=some t ∧ HasBounds t a.bounds

theorem bounds_mono (t : Table) (M0 M1 M2 N0 N1 N2 : Rat)
    (h : TableBound t M0 M1 M2) (h0 : M0≤N0) (h1 : M1≤N1) (h2 : M2≤N2) :
    TableBound t N0 N1 N2 :=
  ⟨bounded_mono _ _ _ h.1 h0,bounded_mono _ _ _ h.2.1 h0,
   bounded_mono _ _ _ h.2.2.1 h0,bounded_mono _ _ _ h.2.2.2.1 h1,
   bounded_mono _ _ _ h.2.2.2.2.1 h1,bounded_mono _ _ _ h.2.2.2.2.2 h2⟩

theorem majorants_add (a b : Table) (A B : Majorants) (ha : HasBounds a A) (hb : HasBounds b B) :
    HasBounds (a.add b) (A.add B) := by
  exact bounds_mono _ _ _ _ _ _ _ (tableBound_add _ _ _ _ _ _ _ _ ha hb)
    (val_esum A.value B.value) (val_esum A.first B.first) (val_esum A.second B.second)

theorem majorants_mul (a b : Table) (A B : Majorants) (ha : HasBounds a A) (hb : HasBounds b B) :
    HasBounds (a.mul b) (A.mul B) := by
  have h := tableBound_mul _ _ _ _ _ _ _ _ ha hb
  refine bounds_mono _ _ _ _ _ _ _ h ?_ ?_ ?_
  · simp only [Majorants.mul,val_eprod]; exact Rat.le_refl
  · have he := val_esum (eprod A.first B.value) (eprod A.value B.first)
    simpa only [val_eprod,Majorants.mul] using he
  · have he := val_esum3 (eprod A.second B.value)
      (eprod (some 1) (eprod A.first B.first)) (eprod A.value B.second)
    simp only [val_eprod] at he
    change val A.second*val B.value+power 1*(val A.first*val B.first)+val A.value*val B.second≤_ at he
    have hp1 : power 1=2 := rfl
    rw [hp1] at he
    change _≤val (esum3 _ _ _)
    have hid : val A.second*val B.value+2*val A.first*val B.first+val A.value*val B.second=
      val A.second*val B.value+2*(val A.first*val B.first)+val A.value*val B.second := by grind
    rw [hid]
    exact he

theorem power_twice (m : Nat) : power (2*m)=power m*power m := by
  rw [show 2*m=m+m by omega,power_add]

theorem power_thrice (m : Nat) : power (3*m)=power m*power m*power m := by
  rw [show 3*m=(m+m)+m by omega,power_add,power_add]

theorem majorants_inv (a : Table) (A : Majorants) (m : Nat) (ha : HasBounds a A)
    (h0 : Bounded (1/a.v0) (power m)) (h1 : Bounded (1/a.v1) (power m))
    (h2 : Bounded (1/a.v2) (power m)) : HasBounds a.inv (A.inv m) := by
  have h := tableBound_inv a (val A.value) (val A.first) (val A.second) (power m) ha h0 h1 h2
  refine bounds_mono _ _ _ _ _ _ _ h (Rat.le_refl) ?_ ?_
  · change val A.first*power m*power m≤val (eprod A.first (some (2*m)))
    rw [val_eprod]
    change _≤val A.first*power (2*m)
    rw [power_twice]
    grind
  · have he := val_esum
      (eprod (some 1) (eprod A.first (eprod A.first (some (3*m)))))
      (eprod A.second (some (2*m)))
    simp only [val_eprod] at he
    change power 1*(val A.first*(val A.first*power (3*m)))+val A.second*power (2*m)≤_ at he
    rw [power_twice,power_thrice] at he
    have hp1 : power 1=2 := rfl
    rw [hp1] at he
    change _≤val (esum _ _)
    have hid : 2*val A.first*val A.first*power m*power m*power m+val A.second*power m*power m=
      2*(val A.first*(val A.first*(power m*power m*power m)))+val A.second*(power m*power m) := by grind
    rw [hid]
    exact he

theorem signDomain_extends (a : Annotation) : a.domain≤signDomain a := by
  unfold signDomain
  cases a.bounds.first <;> simp
  omega

/-- Every inverse node receives an actual nonzero value and its original
`2^(h+1)` reciprocal bound on the chosen shrunk domain. -/
theorem inverse_node_safe (e : Expr) (a : Annotation) (hs : Sound e a)
    (hzero : a.jet.value≠0) (u : Rat) (hu : InDomain (signDomain a) u) :
    ∃ v, e.eval u=some v ∧ v≠0 ∧ Bounded (1/v) (power (reciprocalExponent a.jet.value+1)) := by
  have huold := domain_restrict a.domain (signDomain a) (signDomain_extends a) u hu
  obtain ⟨t,ht,hb⟩ := hs.2 0 0 u (domain_zero _) (domain_zero _) huold
  have hj := table_zero_jet e u t ht
  have he : a.jet=⟨t.v0,t.d01⟩ := Option.some.inj (hs.1.symm.trans hj)
  have hev : a.jet.value=t.v0 := congrArg Jet.value he
  have hLip := table_lipschitz_at_zero e u t _ _ _ hu.1 ht hb
  rw [← hev] at hLip
  have hQuarter : u*val a.bounds.first≤radius (reciprocalExponent a.jet.value)/4 := by
    cases hd : a.bounds.first with
    | none =>
      change u*0≤_
      have hp := radius_pos (reciprocalExponent a.jet.value)
      grind
    | some d =>
      change u*power d≤_
      apply quarter_domain (reciprocalExponent a.jet.value) d (signDomain a) _ u hu.1 hu.2
      simp only [signDomain,hd]
      omega
  have hsafe := inverse_from_quarter_error a.jet.value t.v2
    (radius (reciprocalExponent a.jet.value)) (u*val a.bounds.first)
    (radius_pos _) (reciprocal_lower_bound _ hzero) hLip hQuarter
  have hpower : 2/radius (reciprocalExponent a.jet.value)=power (reciprocalExponent a.jet.value+1) := by
    rw [power_succ]
    unfold radius
    have hn := power_ne_zero (reciprocalExponent a.jet.value)
    grind
  rw [hpower] at hsafe
  exact ⟨t.v2,(table_values e 0 0 u t ht).2.2,hsafe⟩

/-- Soundness of the literal arithmetic evaluator and ALL its stored majorants. -/
theorem annotate_sound (e : Expr) (a : Annotation) (ha : annotate e=some a) : Sound e a := by
  induction e generalizing a with
  | const q =>
    cases Option.some.inj ha
    refine ⟨rfl,?_⟩
    intro x y z hx hy hz
    refine ⟨Table.constant q,rfl,?_⟩
    have hq := magnitude_bound q
    change TableBound (Table.constant q) (val (magnitudeExponent q)) 0 0
    exact ⟨hq,hq,hq,by unfold Table.constant Bounded; grind,
      by unfold Table.constant Bounded; grind,by unfold Table.constant Bounded; grind⟩
  | param =>
    cases Option.some.inj ha
    refine ⟨rfl,?_⟩
    intro x y z hx hy hz
    refine ⟨Table.parameter x y z,rfl,?_⟩
    have hx' : Bounded x 1 := by
      have h1 := radius_le_one 0
      unfold InDomain at hx
      unfold Annotation.parameter at hx
      unfold Bounded
      grind
    have hy' : Bounded y 1 := by
      have h1 := radius_le_one 0
      unfold InDomain at hy
      unfold Annotation.parameter at hy
      unfold Bounded
      grind
    have hz' : Bounded z 1 := by
      have h1 := radius_le_one 0
      unfold InDomain at hz
      unfold Annotation.parameter at hz
      unfold Bounded
      grind
    change TableBound (Table.parameter x y z) 1 1 0
    exact ⟨hx',hy',hz',by unfold Table.parameter Bounded; grind,
      by unfold Table.parameter Bounded; grind,by unfold Table.parameter Bounded; grind⟩
  | neg e ih =>
    unfold annotate at ha
    obtain ⟨a,hca,he⟩ := Option.bind_eq_some_iff.mp ha
    cases Option.some.inj he
    have hs := ih a hca
    refine ⟨?_,?_⟩
    · simp [Expr.jet,hs.1,Annotation.neg]
    · intro x y z hx hy hz
      obtain ⟨t,ht,hb⟩ := hs.2 x y z hx hy hz
      exact ⟨t.neg,by simp [Expr.table,ht],tableBound_neg _ _ _ _ hb⟩
  | add e f ihe ihf =>
    unfold annotate at ha
    obtain ⟨a,hca,hf⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp hf
    cases Option.some.inj he
    have hse := ihe a hca
    have hsf := ihf b hb
    refine ⟨?_,?_⟩
    · simp [Expr.jet,hse.1,hsf.1,Annotation.add]
    · intro x y z hx hy hz
      obtain ⟨t,ht,hbt⟩ := hse.2 x y z
        (domain_restrict _ _ (Nat.le_max_left _ _) _ hx)
        (domain_restrict _ _ (Nat.le_max_left _ _) _ hy)
        (domain_restrict _ _ (Nat.le_max_left _ _) _ hz)
      obtain ⟨r,hr,hbr⟩ := hsf.2 x y z
        (domain_restrict _ _ (Nat.le_max_right _ _) _ hx)
        (domain_restrict _ _ (Nat.le_max_right _ _) _ hy)
        (domain_restrict _ _ (Nat.le_max_right _ _) _ hz)
      exact ⟨t.add r,by simp [Expr.table,ht,hr],majorants_add _ _ _ _ hbt hbr⟩
  | mul e f ihe ihf =>
    unfold annotate at ha
    obtain ⟨a,hca,hf⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp hf
    cases Option.some.inj he
    have hse := ihe a hca
    have hsf := ihf b hb
    refine ⟨?_,?_⟩
    · simp [Expr.jet,hse.1,hsf.1,Annotation.mul]
    · intro x y z hx hy hz
      obtain ⟨t,ht,hbt⟩ := hse.2 x y z
        (domain_restrict _ _ (Nat.le_max_left _ _) _ hx)
        (domain_restrict _ _ (Nat.le_max_left _ _) _ hy)
        (domain_restrict _ _ (Nat.le_max_left _ _) _ hz)
      obtain ⟨r,hr,hbr⟩ := hsf.2 x y z
        (domain_restrict _ _ (Nat.le_max_right _ _) _ hx)
        (domain_restrict _ _ (Nat.le_max_right _ _) _ hy)
        (domain_restrict _ _ (Nat.le_max_right _ _) _ hz)
      exact ⟨t.mul r,by simp [Expr.table,ht,hr],majorants_mul _ _ _ _ hbt hbr⟩
  | inv e ih =>
    unfold annotate at ha
    obtain ⟨a,hca,he⟩ := Option.bind_eq_some_iff.mp ha
    split at he
    next hz => simp at he
    next hzero =>
      cases Option.some.inj he
      have hs := ih a hca
      refine ⟨?_,?_⟩
      · simp [Expr.jet,hs.1,hzero,Annotation.inv]
      · intro x y z hx hy hz
        obtain ⟨t,ht,hb⟩ := hs.2 x y z
          (domain_restrict _ _ (signDomain_extends a) _ hx)
          (domain_restrict _ _ (signDomain_extends a) _ hy)
          (domain_restrict _ _ (signDomain_extends a) _ hz)
        obtain ⟨vx,hvx,hvx0,hvxB⟩ := inverse_node_safe e a hs hzero x hx
        obtain ⟨vy,hvy,hvy0,hvyB⟩ := inverse_node_safe e a hs hzero y hy
        obtain ⟨vz,hvz,hvz0,hvzB⟩ := inverse_node_safe e a hs hzero z hz
        have hv := table_values e x y z t ht
        have he0 := Option.some.inj (hvx.symm.trans hv.1)
        have he1 := Option.some.inj (hvy.symm.trans hv.2.1)
        have he2 := Option.some.inj (hvz.symm.trans hv.2.2)
        subst vx; subst vy; subst vz
        have hr : t.Regular := ⟨hvx0,hvy0,hvz0⟩
        exact ⟨t.inv,by simp [Expr.table,ht,hr],majorants_inv _ _ _ hb hvxB hvyB hvzB⟩

/-- End-to-end certified coordinate estimate with the actual original exponent. -/
theorem annotated_coordinate_error (e : Expr) (a : Annotation) (ha : annotate e=some a)
    (hzero : a.jet.slope=0) (u : Rat) (hu : InDomain a.domain u) :
    ∃ v, e.eval u=some v ∧ Bounded (v-a.jet.value) (val a.bounds.second*u*u) := by
  have hs := annotate_sound e a ha
  obtain ⟨t,ht,hb⟩ := hs.2 0 0 u (domain_zero _) (domain_zero _) hu
  exact ⟨t.v2,coordinate_error e u t a.jet _ _ _ ht hs.1 hzero hb⟩

end ConvexUnfolding.SectionC.AnalyticCircuit

module

public import ConvexUnfolding.Nets.FixedSupport.FixedSupportStrict
public import ConvexUnfolding.Polyhedron.Source.SourceRounding
public import ConvexUnfolding.Formula.CNSCounting
public import ConvexUnfolding.Polyhedron.Generator.GuardCoefficientData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The relief selection of the constructor, as a Lean function of the parsed source

Literal port of the relief choices of the reference program
(`construct`: the three baseline reliefs, `rho`, `rl`) and the reference program
(`perturb_active_guards`: `epsilon`, the active-guard profile), together with the relief
parameter `xi = 2^-(2H+12)` of `reduction_pipeline.reduce_word` / `finite_schedule.source_parameters`.

* `baselineRelief i T = floor_sqrt(factor_i * desired_i, 2048 + 8*bitlen T)` with
  `desired_i = (NU*tau_i + eta)/lambda_i`, `eta = NU/(64T)`, `NU = 2^-600`, `tau = (1,2,0)`,
  `lambda = (BASELINE0_FACTOR, 1, 1)`; `floor_sqrt` is the inherited literal port
  `SourceRounding.floorSqrt` (`floorSqrt_literal`).
* `upperRelief T = 1/(2^768 T)`, `lowerRelief T = upperRelief T / 2^32`,
  `reliefEpsilon N T = 1/(2^100000 (N+1)^4 T^4)`, `reliefParameter H = 1/2^(2H+12)`.
* `selectedRelief N T H` feeds these to the inherited birth schedule
  `FixedGuardConstruction.literalReliefs`; `selectedReliefOf src H` takes `N`, `T` from
  `BinarySource.compileSource src` (`N = weights.length = 3r`, `T = target`).

The constants `factor_i` are rational literals. `baselineFactor_geometry` proves, by kernel
evaluation, that each equals `2 * det(parent footprint) * b0*b1*b2`, with the parent corners read
from the certified vertex table `Cert.vtab` (bound to the macro geometry by `macro_ok`)
and `b0,b1,b2` the actual Lean birth coefficients `coefficients[68+i]` used by the baseline recipes
of `baselinePlan` (parents `(0,9,3)`, `(1,5,6)`, `(2,6,7)`). `glob_f_eq` proves that the box constants `f_i = glob.f_in/glob.f_id` are exactly `factor_i * 2^93 / lambda_i`
.

Proved (every input, no hypothesis beyond validity of the source word):
* `baseline_box`: `f_i/T ≤ t_i < 1/2` for `t_i = baselineRelief i T * 2^350`, every `T ≥ 1`;
* `baseline_assertion`: the Python run-time assertion `relief > 0 ∧ lambda (desired - relief^2/factor) < eta/2^60`
  holds for every `T ≥ 1` (so this step of `construct` never raises);
* `selectedRelief_eq_box`: the selected relief is `boxRelief (1/T) t0 t1 t2 eps xi`;
* `selected_relief_in_box`: for every valid source word and every `H`, the selected relief satisfies
  every hypothesis of `Cert.fixed_facets_strict` / `apex_strict` with the exact `glob` constants;
* `selected_fixed_facets_strict`, `selected_apex_strict`: those two theorems at the
  selected relief of every valid source word.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength reliefExponent)
open ConvexUnfolding.SectionC.FixedGuardConstruction (literalReliefs)
open ConvexUnfolding.SectionC.FixedGuardData ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.CyclicHistory ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.CircuitProgram ConvexUnfolding.SectionD.SourceFanReferenceSupport
open ConvexUnfolding.SectionH.FixedSupport ConvexUnfolding.SectionH.FixedSupport.Cert

/-! ### Constants of `construct` -/

/-- `NU = Q(1, 1<<600)`. -/
def nu : Rat := 1/power 600

/-- The baseline loads `(1,2,0)[i]`. -/
def baselineLoad : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 0

/-- `lambdas = (BASELINE0_FACTOR, 1, 1)`, `BASELINE0_FACTOR = EPS/4`. -/
def baselineLambda : Nat → Rat
  | 0 => (1/5575186299632655785383929568162090376495104 : Rat)
  | _ => 1

/-- `factor = 2*area*ww[0]*ww[1]*ww[2]` of the baseline birth of root `i` (exact literal of the
unchanged constructor; see `baselineFactor_geometry` for the Lean-geometry identity). -/
def baselineFactor : Nat → Rat
  | 0 => (2242245026203003802018052431725431392217746281178656483291286685735893759858287456517130407038728740648635688446997082934112391828363253527988876804762960120863684623433684002557491624687717319245096922504546882914915411815985238163720971541515529874412579499/318605872358578486833502050620863161902403537803606887903211848313093215259912798905810427679462491283062786871538977229011615819690070402016142027932891816801876206802786246445612423602861928390048011853517674701671560524425080506145252181165757890207830712437377933511503135883967912638247413748845911546594317641371924401840556843881954541568 : Rat)
  | 1 => (260145712526332685948466435816097192537140275684386467219843179433670481619696183309155933984307825690074736565001365449908652719190946472088917/691585928146832159752067977281860194436864830637066342817273913109414059824039920319204771059788894454958801130496256694003658397398234389394632444658368896061479960736227580182528 : Rat)
  | _ => (689456532887748412341091025928864226525771923076135523368362606372605438775561506374295123777002660669424246711819671550662770641815708403075633707822895840615989537400762399810037110503526079054572620235058578456575/3665779701564795034165604343510379340601513271792811770590326080473100698303516780632949102318357377360099846033853544092904865782250640151063054360488964161813805896072266351582953398581372788858797090127656750361835731599041893807103478762484147421184 : Rat)

/-! ### The selection, literally -/

/-- `eta = NU/(64*target)`. -/
def eta (T : Nat) : Rat := nu/(64*(T:Rat))

/-- `desired = (NU*(1,2,0)[i]+eta)/lam`. -/
def desired (i T : Nat) : Rat := (nu*(baselineLoad i:Rat)+eta T)/baselineLambda i

/-- `precision = 2048+8*target.bit_length()`. -/
def baselinePrecision (T : Nat) : Nat := 2048+8*bitLength T

/-- `relief = floor_sqrt(factor*desired, precision)`. -/
def baselineRelief (i T : Nat) : Rat :=
  SourceRounding.floorSqrt (baselineFactor i*desired i T) (baselinePrecision T)

/-- `rho = Q(1, (1<<768)*target)`. -/
def upperRelief (T : Nat) : Rat := 1/(power 768*(T:Rat))

/-- `rl = rho/(1<<32)`. -/
def lowerRelief (T : Nat) : Rat := upperRelief T/power 32

/-- `epsilon = Q(1, (1<<100000)*(n+1)**4*target**4)` of `perturb_active_guards`. -/
def reliefEpsilon (N T : Nat) : Rat := 1/(power 100000*(((N+1)^4*T^4 : Nat):Rat))

/-- `xi = Q(1, 1<<relief_parameter_exponent)`, `relief_parameter_exponent = 2H+12`. -/
def reliefParameter (H : Nat) : Rat := 1/power (reliefExponent H)

/-- The 887 fixed birth reliefs of the final reference (`perturb_active_guards(construct(...), xi)`),
on the inherited Lean birth schedule. -/
def selectedRelief (N T H : Nat) : Nat → Rat :=
  literalReliefs (upperRelief T) (lowerRelief T) (reliefEpsilon N T) (reliefParameter H)
    (baselineRelief 0 T) (baselineRelief 1 T) (baselineRelief 2 T)

/-- Number of padded weights `n = len(weights)`. -/
def sourceN (src : BinarySource.Source) : Nat := (BinarySource.compileSource src).weights.length
/-- Padded target `T`. -/
def sourceT (src : BinarySource.Source) : Nat := (BinarySource.compileSource src).target

/-- The selected relief of a parsed source, for the coefficient height `H`. -/
def selectedReliefOf (src : BinarySource.Source) (H : Nat) : Nat → Rat :=
  selectedRelief (sourceN src) (sourceT src) H

/-- The box coordinate `t_i = relief_i / 2^-350`. -/
def boxCoord (i T : Nat) : Rat := baselineRelief i T*power 350

/-! ### The constants are those of the Lean geometry and of Theorem A -/

/-- Footprint of a vertex label in the certified vertex table (`x = X/dx`). -/
def vxy (j : Nat) : Rat × Rat := match vtab[j]? with
  | some v => ((v.x.val:Rat)/(glob.dx:Rat), (v.y.val:Rat)/(glob.dx:Rat))
  | none => (0,0)

/-- Signed footprint determinant `det(p_b-p_a, p_c-p_a)` (Python `det(sub(..),sub(..))`). -/
def parentArea (a b c : Nat) : Rat :=
  ((vxy b).1-(vxy a).1)*((vxy c).2-(vxy a).2)-((vxy b).2-(vxy a).2)*((vxy c).1-(vxy a).1)

/-- Product of the three actual Lean birth coefficients of entry `k`. -/
def coeffProduct (k : Nat) : Rat := match coefficients[k]? with
  | some c => c.b0*c.b1*c.b2
  | none => 0

/-- The three baseline recipes of the Lean plan: parents and coefficient indices. -/
theorem baselinePlan_recipes : baselinePlan.map (fun r => (r.address.parent,r.coefficient))=
    [((0,9,3),68),((1,5,6),69),((2,6,7),70)] := by decide +kernel

theorem baselineFactor_geometry :
    baselineFactor 0=2*parentArea 0 9 3*coeffProduct 68 ∧
    baselineFactor 1=2*parentArea 1 5 6*coeffProduct 69 ∧
    baselineFactor 2=2*parentArea 2 6 7*coeffProduct 70 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

/-- The box constants are `factor_i * 2^93 / lambda_i`. -/
theorem glob_f_eq :
    (glob.f0n:Rat)/glob.f0d=baselineFactor 0/baselineLambda 0*power 93 ∧
    (glob.f1n:Rat)/glob.f1d=baselineFactor 1/baselineLambda 1*power 93 ∧
    (glob.f2n:Rat)/glob.f2d=baselineFactor 2/baselineLambda 2*power 93 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

/-! ### Uniform bounds of the floor square root -/

theorem two_pow_bitLength_ge (T : Nat) : T ≤ 2^(8*bitLength T) := by
  have h1 := bitLength_upper T
  have h2 : 2^(bitLength T) ≤ 2^(8*bitLength T) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The box bounds of one baseline relief, for abstract constants `K = factor/lambda`. -/
theorem relief_bounds (K : Rat) (tau T : Nat) (hK : 0<K) (hT : 1≤T)
    (hU : K*(nu*((tau:Rat)+1/64))<(1/power 351)*(1/power 351))
    (hL : 384*(1/power 2048)≤K*nu) :
    K*power 93/(T:Rat)≤SourceRounding.floorSqrt (K*(nu*(tau:Rat)+nu/(64*(T:Rat)))) (2048+8*bitLength T)*power 350 ∧
    SourceRounding.floorSqrt (K*(nu*(tau:Rat)+nu/(64*(T:Rat)))) (2048+8*bitLength T)*power 350<1/2 := by
  generalize hp : 2048+8*bitLength T = p
  have hTq : (1:Rat)≤(T:Rat) := by exact_mod_cast hT
  have hT0 : (T:Rat)≠0 := by grind
  generalize hw : 1/(T:Rat) = w
  have hwT : w*(T:Rat)=1 := by rw [← hw, Rat.div_mul_cancel hT0]
  have hw0 : 0<w := by rw [← hw]; exact inverse_positive _ (by grind)
  have hw1 : w≤1 := by
    have h := Rat.mul_le_mul_of_nonneg_left hTq (Rat.le_of_lt hw0)
    grind
  have hnu : 0<nu := inverse_positive _ (power_pos 600)
  have he : nu/(64*(T:Rat))=nu*w/64 := by
    rw [← hw]; simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]; grind
  rw [he]
  generalize hq : K*(nu*(tau:Rat)+nu*w/64) = q
  have hKnu : 0<K*nu := Rat.mul_pos hK hnu
  have htau : (0:Rat)≤(tau:Rat) := by exact_mod_cast Nat.zero_le tau
  have hKnut : 0≤K*nu*(tau:Rat) := Rat.mul_nonneg (Rat.le_of_lt hKnu) htau
  have hKnuw : 0<K*nu*w := Rat.mul_pos hKnu hw0
  have hq' : q=K*nu*(tau:Rat)+K*nu*w/64 := by rw [← hq]; grind
  have hq0 : 0≤q := by grind
  -- upper: q ≤ K nu (tau + 1/64)
  have hKw : K*nu*w≤K*nu := by
    have := Rat.mul_le_mul_of_nonneg_left hw1 (Rat.le_of_lt hKnu); grind
  have hqU : q<(1/power 351)*(1/power 351) := by
    have : q≤K*(nu*((tau:Rat)+1/64)) := by grind
    grind
  obtain ⟨hr0,hr2,hr3⟩ := SourceRounding.floorSqrt_bounds q p hq0
  generalize hr : SourceRounding.floorSqrt q p = r at hr0 hr2 hr3
  generalize ha : 1/power 351 = a at hqU
  have ha0 : 0<a := by rw [← ha]; exact inverse_positive _ (power_pos 351)
  have hap : a*power 351=1 := by rw [← ha, Rat.div_mul_cancel (power_ne_zero 351)]
  have hra : r<a := by
    apply Classical.byContradiction
    intro hn
    have hn' : a≤r := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left hn' (Rat.le_of_lt ha0)
    have h2 := Rat.mul_le_mul_of_nonneg_right hn' hr0
    grind
  have h350 : power 351=power 350*2 := power_succ 350
  have hup : r*power 350<1/2 := by
    have h := Rat.mul_lt_mul_of_pos_left hra (power_pos 350)
    have : a*power 350=1/2 := by
      have : a*(power 350*2)=1 := by rw [← h350]; exact hap
      grind
    rw [Rat.mul_comm (power 350) r, Rat.mul_comm (power 350) a, this] at h
    exact h
  refine ⟨?_,hup⟩
  -- lower
  generalize hd : 1/(2:Rat)^p = d at hr3
  have hd0 : 0≤d := by rw [← hd]; exact Rat.le_of_lt (inverse_positive _ (Rat.pow_pos (by decide)))
  have ha1 : a≤1 := by rw [← ha]; exact radius_le_one 351
  have hd1 : d≤1 := by
    rw [← hd]
    have := radius_le_one p
    simpa [radius, power] using this
  have hrd : r*d≤d := by
    have := Rat.mul_le_mul_of_nonneg_right (show r≤1 by grind) hd0; grind
  have hdd : d*d≤d := by
    have := Rat.mul_le_mul_of_nonneg_left hd1 hd0; grind
  have hsq : q<r*r+3*d := by
    have : (r+d)*(r+d)=r*r+2*(r*d)+d*d := by grind
    grind
  -- d ≤ 2^-2048 * w
  have hpT : power 2048*(T:Rat)≤(2:Rat)^p := by
    change power 2048*(T:Rat)≤power p
    rw [← hp, power_add]
    have h8 := two_pow_bitLength_ge T
    have h8q : (T:Rat)≤power (8*bitLength T) := by
      unfold power; exact_mod_cast h8
    exact Rat.mul_le_mul_of_nonneg_left h8q (power_nonneg 2048)
  have hdw : d≤(1/power 2048)*w := by
    -- d = 1/2^p ≤ 1/(2^2048 T) = (1/2^2048) w
    have hpos : 0<power 2048*(T:Rat) := Rat.mul_pos (power_pos 2048) (by grind)
    have h := positive_inverse_bound ((2:Rat)^p) (power 2048*(T:Rat)) hpos hpT
    have : 1/(power 2048*(T:Rat))=(1/power 2048)*w := by
      rw [← hw]; simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]; grind
    unfold Bounded at h
    rw [← hd, ← this]; exact h.2
  have h3d : 3*d≤K*nu*w/128 := by
    have := Rat.mul_le_mul_of_nonneg_right hL (Rat.le_of_lt hw0)
    grind
  have hrr : K*nu*w/128≤r*r := by grind
  -- r ≥ r*r*power 351
  have hrr2 : r*r*power 351≤r := by
    have h := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hra) hr0
    have := Rat.mul_le_mul_of_nonneg_right h (power_nonneg 351)
    have e : r*a*power 351=r := by rw [Rat.mul_assoc, hap, Rat.mul_one]
    grind
  have hcst : nu*power 701/128=power 94 := by decide +kernel
  have hfin : K*w*power 94≤r*power 350 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hrr (power_nonneg 701)
    have h2 := Rat.mul_le_mul_of_nonneg_right hrr2 (power_nonneg 350)
    have e1 : r*r*power 351*power 350=r*r*power 701 := by
      rw [Rat.mul_assoc (r*r), ← power_add]
    have e2 : K*nu*w/128*power 701=K*w*(nu*power 701/128) := by grind
    rw [hcst] at e2
    grind
  have h93 : K*w*power 93≤K*w*power 94 := by
    have := Rat.mul_le_mul_of_nonneg_left (power_mono 93 94 (by decide)) (Rat.le_of_lt (Rat.mul_pos hK hw0))
    exact this
  have e3 : K*power 93/(T:Rat)=K*w*power 93 := by
    rw [← hw]; simp only [Rat.div_def]; grind
  grind


/-- The Python assertion, for abstract constants: `lambda (desired - relief^2/factor) < eta/2^60`
in the form `(q - r^2)/K < NU/(64 T 2^60)`, and `relief > 0`. -/
theorem relief_assertion (K : Rat) (tau T : Nat) (hK : 0<K) (hT : 1≤T)
    (hU : K*(nu*((tau:Rat)+1/64))<(1/power 351)*(1/power 351))
    (hL : 384*(1/power 2048)≤K*nu)
    (hA : 3*(1/power 2048)*(1/K)<nu/(64*power 60)) :
    0<SourceRounding.floorSqrt (K*(nu*(tau:Rat)+nu/(64*(T:Rat)))) (2048+8*bitLength T) ∧
    ((K*(nu*(tau:Rat)+nu/(64*(T:Rat))))-
      SourceRounding.floorSqrt (K*(nu*(tau:Rat)+nu/(64*(T:Rat)))) (2048+8*bitLength T)*
      SourceRounding.floorSqrt (K*(nu*(tau:Rat)+nu/(64*(T:Rat)))) (2048+8*bitLength T))*(1/K)<
      nu/(64*(T:Rat))/power 60 := by
  have hb := relief_bounds K tau T hK hT hU hL
  generalize hp : 2048+8*bitLength T = p at hb ⊢
  have hTq : (1:Rat)≤(T:Rat) := by exact_mod_cast hT
  have hT0 : (T:Rat)≠0 := by grind
  generalize hw : 1/(T:Rat) = w
  have hwT : w*(T:Rat)=1 := by rw [← hw, Rat.div_mul_cancel hT0]
  have hw0 : 0<w := by rw [← hw]; exact inverse_positive _ (by grind)
  have hnu : 0<nu := inverse_positive _ (power_pos 600)
  have he : nu/(64*(T:Rat))=nu*w/64 := by
    rw [← hw]; simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]; grind
  rw [he] at hb ⊢
  generalize hq : K*(nu*(tau:Rat)+nu*w/64) = q at hb ⊢
  have hKnu : 0<K*nu := Rat.mul_pos hK hnu
  have htau : (0:Rat)≤(tau:Rat) := by exact_mod_cast Nat.zero_le tau
  have hKnut : 0≤K*nu*(tau:Rat) := Rat.mul_nonneg (Rat.le_of_lt hKnu) htau
  have hKnuw : 0<K*nu*w := Rat.mul_pos hKnu hw0
  have hq' : q=K*nu*(tau:Rat)+K*nu*w/64 := by rw [← hq]; grind
  have hq0 : 0≤q := by grind
  obtain ⟨hlo,hhi⟩ := hb
  obtain ⟨he0,he1⟩ := SourceRounding.floorSqrt_error q p hq0
  generalize hr : SourceRounding.floorSqrt q p = r at hlo hhi he0 he1 ⊢
  have hr0 : 0≤r := by rw [← hr]; exact (SourceRounding.floorSqrt_bounds q p hq0).1
  -- positivity: r*power 350 ≥ K w 2^93 > 0
  have hpos : 0<K*power 93/(T:Rat) := by
    have := Rat.mul_pos (Rat.mul_pos hK (power_pos 93)) (inverse_positive _ (show (0:Rat)<T by grind))
    simpa only [Rat.div_def, Rat.one_mul] using this
  have hr350 : 0<r*power 350 := by grind
  have hrpos : 0<r := by
    apply Classical.byContradiction
    intro hn
    have : r=0 := by grind
    rw [this, Rat.zero_mul] at hr350
    exact absurd hr350 (by decide)
  refine ⟨hrpos,?_⟩
  -- error ≤ 3 d with d = 2^-p ≤ 2^-2048 w
  have h350 : power 350≤power 350*2 := by have := power_pos 350; grind
  have hr1 : r≤1 := by
    apply Classical.byContradiction
    intro hn
    have hn' : 1≤r := by grind
    have h3 := Rat.mul_le_mul_of_nonneg_right hn' (power_nonneg 350)
    have h4 := power_one_le 350
    rw [Rat.one_mul] at h3
    grind
  generalize hd : (2:Rat)^p = P at he1
  have hP : 0<P := by rw [← hd]; exact Rat.pow_pos (by decide)
  have hPone : 1≤P := by rw [← hd]; exact power_one_le p
  have hd0 : 0<1/P := inverse_positive P hP
  have hd1 : 1/P≤1 := by
    have h := positive_inverse_bound P 1 (by decide) hPone
    unfold Bounded at h; grind
  have e1 : 2*r/P=2*(r*(1/P)) := by simp only [Rat.div_def]; grind
  have e2 : 1/(P*P)=(1/P)*(1/P) := by simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
  have hrd : r*(1/P)≤1/P := by
    have := Rat.mul_le_mul_of_nonneg_right hr1 (Rat.le_of_lt hd0); grind
  have hdd : (1/P)*(1/P)≤1/P := by
    have := Rat.mul_le_mul_of_nonneg_left hd1 (Rat.le_of_lt hd0); grind
  have herr : q-r*r<3*(1/P) := by rw [e1, e2] at he1; grind
  have hpT : power 2048*(T:Rat)≤P := by
    rw [← hd]
    change power 2048*(T:Rat)≤power p
    rw [← hp, power_add]
    have h8 := two_pow_bitLength_ge T
    have h8q : (T:Rat)≤power (8*bitLength T) := by
      unfold power; exact_mod_cast h8
    exact Rat.mul_le_mul_of_nonneg_left h8q (power_nonneg 2048)
  have hdw : 1/P≤(1/power 2048)*w := by
    have hpos : 0<power 2048*(T:Rat) := Rat.mul_pos (power_pos 2048) (by grind)
    have h := positive_inverse_bound P (power 2048*(T:Rat)) hpos hpT
    have : 1/(power 2048*(T:Rat))=(1/power 2048)*w := by
      rw [← hw]; simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]; grind
    unfold Bounded at h
    rw [← this]; exact h.2
  have hiK : 0<1/K := inverse_positive K hK
  have h1 : (q-r*r)*(1/K)<(3*((1/power 2048)*w))*(1/K) := by
    apply Rat.mul_lt_mul_of_pos_right _ hiK
    grind
  have h2 := Rat.mul_lt_mul_of_pos_right hA hw0
  have e3 : (3*((1/power 2048)*w))*(1/K)=3*(1/power 2048)*(1/K)*w := by grind
  have e4 : nu*w/64/power 60=nu/(64*power 60)*w := by
    simp only [Rat.div_def, Rat.inv_mul_rev]; grind
  rw [e4]; rw [e3] at h1
  grind

/-! ### Instantiation at the three actual baselines -/

/-- `K_i = factor_i / lambda_i`. -/
def baselineK (i : Nat) : Rat := baselineFactor i/baselineLambda i

theorem baselineK_facts (i : Nat) : 0<baselineK i ∧
    baselineK i*(nu*((baselineLoad i:Rat)+1/64))<(1/power 351)*(1/power 351) ∧
    384*(1/power 2048)≤baselineK i*nu ∧
    3*(1/power 2048)*(1/baselineK i)<nu/(64*power 60) := by
  rcases i with _ | _ | i
  · refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  · refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  · have e1 : baselineK (i+2)=baselineK 2 := rfl
    have e2 : baselineLoad (i+2)=baselineLoad 2 := rfl
    rw [e1, e2]
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

/-- `factor*desired = K*(NU*tau + NU/(64T))` (exact rational identity). -/
theorem selection_q (i T : Nat) : baselineFactor i*desired i T=
    baselineK i*(nu*(baselineLoad i:Rat)+nu/(64*(T:Rat))) := by
  unfold desired eta baselineK
  simp only [Rat.div_def]
  grind

/-- **Box bounds of the selected baseline reliefs**, for every target `T ≥ 1`:
`f_i/T ≤ t_i < 1/2` with `f_i = factor_i 2^93/lambda_i` and `t_i = relief_i 2^350`. -/
theorem baseline_box (i T : Nat) (hT : 1≤T) :
    baselineK i*power 93/(T:Rat)≤boxCoord i T ∧ boxCoord i T<1/2 := by
  obtain ⟨hK,hU,hL,_⟩ := baselineK_facts i
  unfold boxCoord baselineRelief baselinePrecision
  rw [selection_q]
  exact relief_bounds (baselineK i) (baselineLoad i) T hK hT hU hL

/-- **The run-time assertion of the baseline step of `construct` holds for every `T ≥ 1`**:
`relief > 0` and `lam*(desired - relief*relief/factor) < eta/2^60`. -/
theorem baseline_assertion (i T : Nat) (hT : 1≤T) :
    0<baselineRelief i T ∧
    baselineLambda i*(desired i T-baselineRelief i T*baselineRelief i T/baselineFactor i)<
      eta T/power 60 := by
  obtain ⟨hK,hU,hL,hA⟩ := baselineK_facts i
  have h := relief_assertion (baselineK i) (baselineLoad i) T hK hT hU hL hA
  have hc : 0<baselineFactor i := by
    rcases i with _ | _ | i
    · decide +kernel
    · decide +kernel
    · show 0<baselineFactor 2; decide +kernel
  have hl : 0<baselineLambda i := by
    rcases i with _ | _ | i
    · decide +kernel
    · decide +kernel
    · show 0<baselineLambda 2; decide +kernel
  have hq := selection_q i T
  unfold baselineRelief baselinePrecision
  rw [hq]
  refine ⟨h.1,?_⟩
  generalize SourceRounding.floorSqrt (baselineK i*(nu*(baselineLoad i:Rat)+nu/(64*(T:Rat))))
    (2048+8*bitLength T) = r at h ⊢
  have hc0 : baselineFactor i≠0 := by grind
  have hl0 : baselineLambda i≠0 := by grind
  have key : baselineLambda i*(desired i T-r*r/baselineFactor i)=
      (baselineK i*(nu*(baselineLoad i:Rat)+nu/(64*(T:Rat)))-r*r)*(1/baselineK i) := by
    rw [← hq]
    unfold baselineK
    simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv, Rat.one_mul]
    have i1 := Rat.mul_inv_cancel _ hc0
    have i2 := Rat.mul_inv_cancel _ hl0
    grind
  rw [key]
  unfold eta
  exact h.2

/-! ### The selected relief is a point of the Theorem A box -/

theorem selectedRelief_eq_box (N T H : Nat) (hT : 0<T) :
    selectedRelief N T H=boxRelief (1/(T:Rat)) (boxCoord 0 T) (boxCoord 1 T) (boxCoord 2 T)
      (reliefEpsilon N T) (reliefParameter H) := by
  have hTq : (0:Rat)<(T:Rat) := by exact_mod_cast hT
  have hT0 : (T:Rat)≠0 := by grind
  have e1 : upperRelief T=1/(T:Rat)/power 768 := by
    unfold upperRelief; simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
  have e2 : lowerRelief T=1/(T:Rat)/power 800 := by
    unfold lowerRelief
    rw [e1, show (800:Nat)=768+32 from rfl, power_add]
    simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
    grind
  have e3 : ∀ i, baselineRelief i T=boxCoord i T/power 350 := by
    intro i; unfold boxCoord
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (power_ne_zero 350), Rat.mul_one]
  unfold selectedRelief boxRelief
  rw [e1, e2, e3 0, e3 1, e3 2]

theorem reliefEpsilon_bounds (N T : Nat) (hT : 0<T) :
    0≤reliefEpsilon N T ∧ reliefEpsilon N T≤1/power 260 := by
  have hD : 1≤(N+1)^4*T^4 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hT)
  have hDq : (1:Rat)≤(((N+1)^4*T^4 : Nat):Rat) := by exact_mod_cast hD
  have hx : power 260≤power 100000*(((N+1)^4*T^4 : Nat):Rat) := by
    have h1 := power_mono 260 100000 (by decide)
    have h2 := Rat.mul_le_mul_of_nonneg_left hDq (power_nonneg 100000)
    grind
  have hpos : 0<power 100000*(((N+1)^4*T^4 : Nat):Rat) :=
    Rat.mul_pos (power_pos _) (by grind)
  have h := positive_inverse_bound _ _ (power_pos 260) hx
  unfold Bounded at h
  exact ⟨Rat.le_of_lt (inverse_positive _ hpos), h.2⟩

theorem reliefParameter_bounds (H : Nat) : 0≤reliefParameter H ∧ reliefParameter H≤1 :=
  ⟨radius_nonneg (reliefExponent H), radius_le_one (reliefExponent H)⟩

theorem sourceT_pos {x : _} (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    0<sourceT src := by
  have hc : BinarySource.compile x=some (BinarySource.compileSource src) := by
    simp [BinarySource.compile, hx]
  exact (BinarySource.compiled_contract x _ hc).2.2.2.2.1

/-- **Goal (2).** For every valid source word and every coefficient height `H`, the selected relief
is `boxRelief` at a point satisfying every hypothesis of `Cert.fixed_facets_strict`, with the exact
constants `f_i = glob.f_in/glob.f_id`. -/
theorem selected_relief_in_box {x : _} (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (H : Nat) :
    InReliefBox ((glob.f0n:Rat)/glob.f0d) ((glob.f1n:Rat)/glob.f1d) ((glob.f2n:Rat)/glob.f2d)
      (selectedReliefOf src H) (sourceT src:Rat) (boxCoord 0 (sourceT src))
      (boxCoord 1 (sourceT src)) (boxCoord 2 (sourceT src))
      (reliefEpsilon (sourceN src) (sourceT src)) (reliefParameter H) := by
  have hT := sourceT_pos src hx
  have hT1 : 1≤sourceT src := hT
  obtain ⟨g0,g1,g2⟩ := glob_f_eq
  obtain ⟨b0l,b0h⟩ := baseline_box 0 (sourceT src) hT1
  obtain ⟨b1l,b1h⟩ := baseline_box 1 (sourceT src) hT1
  obtain ⟨b2l,b2h⟩ := baseline_box 2 (sourceT src) hT1
  obtain ⟨e0,e1⟩ := reliefEpsilon_bounds (sourceN src) (sourceT src) hT
  obtain ⟨x0,x1⟩ := reliefParameter_bounds H
  unfold baselineK at b0l b1l b2l
  refine ⟨by exact_mod_cast hT1, ?_, b0h, ?_, b1h, ?_, b2h, e0, e1, x0, x1, ?_⟩
  · rw [g0]; exact b0l
  · rw [g1]; exact b1l
  · rw [g2]; exact b2l
  · exact selectedRelief_eq_box _ _ H hT


theorem selected_fixed_facets_strict {x : _} (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (H : Nat)
    (env : List Node) (hrun : run [] MacroCircuitData.program=some env) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env) (fixedActions (selectedReliefOf src H))=some out)
    (i k : Nat) (f g : EFacet) (hf : out[i]?=some f) (hg : out[k]?=some g)
    (t u : Labels) (ht : labels14[i]?=some t) (hu : labels14[k]?=some u) :
    ((u.1≠t.1 ∧ u.1≠t.2.1 ∧ u.1≠t.2.2) → signedSide (f.value 0) (g.value 0).p0<0) ∧
    ((u.2.1≠t.1 ∧ u.2.1≠t.2.1 ∧ u.2.1≠t.2.2) → signedSide (f.value 0) (g.value 0).p1<0) ∧
    ((u.2.2≠t.1 ∧ u.2.2≠t.2.1 ∧ u.2.2≠t.2.2) → signedSide (f.value 0) (g.value 0).p2<0) := by
  obtain ⟨hT,h0l,h0h,h1l,h1h,h2l,h2h,he0,he1,hx0,hx1,hrel⟩ := selected_relief_in_box src hx H
  rw [hrel] at hh
  exact fixed_facets_strict env hrun _ _ _ _ _ _ hT h0l h0h h1l h1h h2l h2h he0 he1 hx0 hx1 out hh
    i k f g hf hg t u ht hu


theorem selected_apex_strict {x : _} (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (H : Nat)
    (env : List Node) (hrun : run [] MacroCircuitData.program=some env) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env) (fixedActions (selectedReliefOf src H))=some out)
    (i : Nat) (hi : 1≤i) (f : EFacet) (hf : out[i]?=some f) :
    signedSide (f.value 0) ConvexUnfolding.SectionE.SourceComparisonPyramid.apex<0 := by
  obtain ⟨hT,h0l,h0h,h1l,h1h,h2l,h2h,he0,he1,hx0,hx1,hrel⟩ := selected_relief_in_box src hx H
  rw [hrel] at hh
  exact apex_strict env hrun _ _ _ _ _ _ hT h0l h0h h1l h1h h2l h2h he0 he1 hx0 hx1 out hh i hi f hf

end ConvexUnfolding.SectionI.ReliefSelection

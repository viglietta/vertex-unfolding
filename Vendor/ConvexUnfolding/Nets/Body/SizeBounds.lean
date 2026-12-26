module

public import ConvexUnfolding.Nets.Body.Spec

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Size bounds of the constructor: exact statement and reduction to per-facet bounds

Module `ConvexUnfolding.Nets.Body.SizeBounds`, namespace `ConvexUnfolding.SectionI.Con`.

* `SizeBoundsStatement`: the design notes `size_bounds` statement, as a `Prop` (so that REG
  can take it as an explicit hypothesis).
* `certificate_le`: if every facet of `fs` satisfies `FacetBound D E` (its coordinate annotations
  have domain `≤ D` and second exponent `≤ E`, its normal annotations domain `≤ D`, its sign
  conditions sign-domain `≤ D`), then `checkBody fs = some cert` has `cert.domain ≤ D` and
  `cert.error ≤ E`. (The converse direction is `checkBody`'s own max rule.)
* `Cv_le`: if every reference coordinate of the `901+N` vertices has `ratBits ≤ B`, then `Cv o ≤ B`.
* `size_bounds_of_facet_bounds`: per-facet and per-vertex linear bounds imply `SizeBoundsStatement`.
* `vertexCount_le`, `facets_length_le`: the vertex and facet counts are linear in `|x|`.

See the design notes §4.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.LiteralBodyCertificate
open ConvexUnfolding.SectionC.AnalyticCircuit ConvexUnfolding.SectionC.AnnotatedFiniteFamily
open ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

/-- The design notes `size_bounds`, as a proposition. -/
def SizeBoundsStatement : Prop :=
  ∃ c d : Nat, ∀ x src o (H : W → Nat), BinarySource.parse x=some src →
    reference H x=some o → o.certificate.error+o.certificate.domain+Cv o≤c*(x.length+H x)+d

/-- Coordinate record with annotation domain `≤ D` and second exponent `≤ E`. -/
def CoordBound (D E : Nat) (c : Coordinate) : Prop :=
  ∃ a, checkCoordinate c=some a ∧ a.domain≤D ∧ secondExponent a≤E

/-- Circuit with annotation domain `≤ D`. -/
def ExprBound (D : Nat) (e : DividedDifference.Expr) : Prop := ∃ a, annotate e=some a ∧ a.domain≤D

/-- Sign condition with sign domain `≤ D`. -/
def SignBound (D : Nat) (s : SignCondition) : Prop := ∃ a, checkSign s=some a ∧ signDomain a≤D

/-- All certificate conditions of one facet are bounded by `D` (domains) and `E` (error). -/
def FacetBound (D E : Nat) (f : EFacet) : Prop :=
  (∀ c, c∈coordinates [f] → CoordBound D E c) ∧ (∀ e, e∈normals [f] → ExprBound D e) ∧
    ∀ s, s∈signs [f] → SignBound D s

theorem checkCoordinates_le (D E : Nat) : ∀ (cs : List Coordinate) (out : CoordinateCertificate),
    checkCoordinates cs=some out → (∀ c, c∈cs → CoordBound D E c) → out.domain≤D ∧ out.error≤E
  | [], out, h, _ => by
    simp only [checkCoordinates,Option.some.injEq] at h
    subst h; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | c::cs, out, h, hb => by
    unfold checkCoordinates at h
    obtain ⟨a,ha,ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,hct,hout⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj hout
    obtain ⟨a',ha',hd,he⟩ := hb c (by simp)
    have e : a=a' := Option.some.inj (ha.symm.trans ha')
    subst e
    obtain ⟨h1,h2⟩ := checkCoordinates_le D E cs t hct (fun d hd => hb d (by simp [hd]))
    exact ⟨Nat.max_le.mpr ⟨hd,h1⟩,Nat.max_le.mpr ⟨he,h2⟩⟩

theorem checkDomains_le (D : Nat) : ∀ (es : List DividedDifference.Expr) (k : Nat),
    checkDomains es=some k → (∀ e, e∈es → ExprBound D e) → k≤D
  | [], k, h, _ => by
    simp only [checkDomains,Option.some.injEq] at h
    subst h; exact Nat.zero_le _
  | e::es, k, h, hb => by
    unfold checkDomains at h
    obtain ⟨a,ha,ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,hct,hout⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj hout
    obtain ⟨a',ha',hd⟩ := hb e (by simp)
    have e : a=a' := Option.some.inj (ha.symm.trans ha')
    subst e
    exact Nat.max_le.mpr ⟨hd,checkDomains_le D es t hct (fun d hd => hb d (by simp [hd]))⟩

theorem checkSigns_le (D : Nat) : ∀ (ss : List SignCondition) (k : Nat),
    checkSigns ss=some k → (∀ s, s∈ss → SignBound D s) → k≤D
  | [], k, h, _ => by
    simp only [checkSigns,Option.some.injEq] at h
    subst h; exact Nat.zero_le _
  | s::ss, k, h, hb => by
    unfold checkSigns at h
    obtain ⟨a,ha,ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,hct,hout⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj hout
    obtain ⟨a',ha',hd⟩ := hb s (by simp)
    have e : a=a' := Option.some.inj (ha.symm.trans ha')
    subst e
    exact Nat.max_le.mpr ⟨hd,checkSigns_le D ss t hct (fun d hd => hb d (by simp [hd]))⟩

theorem mem_coordinates (fs : List EFacet) (c : Coordinate) (h : c∈coordinates fs) :
    ∃ f, f∈fs ∧ c∈coordinates [f] := by
  obtain ⟨f,hf,hc⟩ := List.mem_flatMap.mp h
  exact ⟨f,hf,by simp only [coordinates,List.flatMap_cons,List.flatMap_nil,List.append_nil]; exact hc⟩

theorem mem_normals (fs : List EFacet) (e : DividedDifference.Expr) (h : e∈normals fs) :
    ∃ f, f∈fs ∧ e∈normals [f] := by
  obtain ⟨f,hf,hc⟩ := List.mem_flatMap.mp h
  exact ⟨f,hf,by simp only [normals,List.flatMap_cons,List.flatMap_nil,List.append_nil]; exact hc⟩

theorem mem_signs (fs : List EFacet) (s : SignCondition) (h : s∈signs fs) :
    ∃ f, f∈fs ∧ s∈signs [f] := by
  obtain ⟨f,hf,hc⟩ := List.mem_flatMap.mp h
  exact ⟨f,hf,by simp only [signs,List.flatMap_cons,List.flatMap_nil,List.append_nil]; exact hc⟩

/-- Per-facet bounds bound the whole certificate. -/
theorem certificate_le (fs : List EFacet) (cert : Certificate) (D E : Nat)
    (hc : checkBody fs=some cert) (hb : ∀ f, f∈fs → FacetBound D E f) :
    cert.domain≤D ∧ cert.error≤E := by
  unfold checkBody at hc
  obtain ⟨cc,hcc,hrest⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨nd,hnd,hrest⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨sd,hsd,hout⟩ := Option.bind_eq_some_iff.mp hrest
  cases Option.some.inj hout
  have h1 := checkCoordinates_le D E _ cc hcc (fun c hc => by
    obtain ⟨f,hf,hm⟩ := mem_coordinates fs c hc; exact (hb f hf).1 c hm)
  have h2 := checkDomains_le D _ nd hnd (fun e he => by
    obtain ⟨f,hf,hm⟩ := mem_normals fs e he; exact (hb f hf).2.1 e hm)
  have h3 := checkSigns_le D _ sd hsd (fun s hs => by
    obtain ⟨f,hf,hm⟩ := mem_signs fs s hs; exact (hb f hf).2.2 s hm)
  exact ⟨Nat.max_le.mpr ⟨h1.1,Nat.max_le.mpr ⟨h2,h3⟩⟩,h1.2⟩

theorem maxList_le (l : List Nat) (B : Nat) (h : ∀ a, a∈l → a≤B) : maxList l≤B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [maxList,List.foldr_cons]
    exact Nat.max_le.mpr ⟨h a (by simp),ih (fun b hb => h b (by simp [hb]))⟩

theorem le_maxList (l : List Nat) (a : Nat) (h : a∈l) : a≤maxList l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [maxList,List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Bit-size bounds of the reference coordinates bound `Cv`. -/
theorem Cv_le (o : Output) (B : Nat)
    (h : ∀ v, v<vertexCount o → ratBits (refPoint o v).x≤B ∧ ratBits (refPoint o v).y≤B ∧
      ratBits (refPoint o v).z≤B) : Cv o≤B := by
  unfold Cv Cp heightBits
  refine Nat.max_le.mpr ⟨maxList_le _ _ ?_,maxList_le _ _ ?_⟩
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    have := h v (List.mem_range.mp hv)
    exact Nat.max_le.mpr ⟨this.1,this.2.1⟩
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact (h v (List.mem_range.mp hv)).2.2

/-- `Cv` is attained: every reference coordinate has at most `Cv o` bits. -/
theorem ratBits_le_Cv (o : Output) (v : Nat) (hv : v<vertexCount o) :
    ratBits (refPoint o v).x≤Cv o ∧ ratBits (refPoint o v).y≤Cv o ∧ ratBits (refPoint o v).z≤Cv o := by
  have hm : v∈List.range (vertexCount o) := List.mem_range.mpr hv
  have hx := le_maxList _ _ (List.mem_map_of_mem (f := fun v => max (ratBits (refPoint o v).x)
    (ratBits (refPoint o v).y)) hm)
  have hz := le_maxList _ _ (List.mem_map_of_mem (f := fun v => ratBits (refPoint o v).z) hm)
  unfold Cv Cp heightBits
  refine ⟨?_,?_,?_⟩
  · exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) hx) (Nat.le_max_left _ _)
  · exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hx) (Nat.le_max_left _ _)
  · exact Nat.le_trans hz (Nat.le_max_right _ _)

/-- **Reduction of `size_bounds`** to linear per-facet annotation bounds and linear bit-size
bounds of the reference coordinates. -/
theorem size_bounds_of_facet_bounds (cD dD cE dE cC dC : Nat)
    (hfacet : ∀ x src o (H : W → Nat), BinarySource.parse x=some src → reference H x=some o →
      ∀ f, f∈o.facets → FacetBound (cD*(x.length+H x)+dD) (cE*(x.length+H x)+dE) f)
    (hbits : ∀ x src o (H : W → Nat), BinarySource.parse x=some src → reference H x=some o →
      ∀ v, v<vertexCount o → ratBits (refPoint o v).x≤cC*(x.length+H x)+dC ∧
        ratBits (refPoint o v).y≤cC*(x.length+H x)+dC ∧ ratBits (refPoint o v).z≤cC*(x.length+H x)+dC) :
    SizeBoundsStatement := by
  refine ⟨cE+cD+cC,dE+dD+dC,?_⟩
  intro x src o H hx hr
  obtain ⟨p,hp,_,_,_,_,hcert,_⟩ := reference_spec H x src hx
  have e : o=p := Option.some.inj (hr.symm.trans hp)
  subst e
  have hc := certificate_le o.facets o.certificate _ _ hcert (hfacet x src o H hx hr)
  have hv := Cv_le o _ (hbits x src o H hx hr)
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- The vertex count is linear in the input length. -/
theorem vertexCount_le (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (hr : reference H x=some o) :
    vertexCount o≤901+12*x.length := by
  obtain ⟨p,hp,_,hn,_⟩ := reference_spec H x src hx
  have e : o=p := Option.some.inj (hr.symm.trans hp)
  subst e
  have hc := compile_of_parse hx
  have hb := (BinarySource.compiled_triple_bound x _ hc).2
  have hl := (BinarySource.compiled_contract x _ hc).2.1
  have hN := Interface.srcN_of_parse hx
  unfold vertexCount
  omega

/-- The facet count is linear in the input length. -/
theorem facets_length_le (H : W → Nat) (x : W) (o : Output) (hr : reference H x=some o) :
    o.facets.length≤1798+24*x.length :=
  BinarySourceAssembly.actual_face_bound x _ _ o hr

/-! ## Quadratic form (the linear form is contradicted by exact measurement)

The reference program measures
`unsqueezed_height_bits` growing like `(N+7)·L` (slope in `L`: 18.9, 31.0, 55.4, 103.2 at
`N = 12, 24, 48, 96`), i.e. `Cv = Θ(N·L)`; with `N ≤ 12|x|` and `L = 545H+3329` this is quadratic in
`|x|+H`, so `SizeBoundsStatement` (linear) is expected to be false. The quadratic form below is the one
REG should consume. -/

/-- `size_bounds` with a quadratic right-hand side. -/
def SizeBoundsQuadStatement : Prop :=
  ∃ c d : Nat, ∀ x src o (H : W → Nat), BinarySource.parse x=some src →
    reference H x=some o → o.certificate.error+o.certificate.domain+Cv o≤c*(x.length+H x)^2+d

theorem quad_of_linear (h : SizeBoundsStatement) : SizeBoundsQuadStatement := by
  obtain ⟨c,d,h⟩ := h
  refine ⟨c,c+d,fun x src o H hx hr => ?_⟩
  have h1 := h x src o H hx hr
  have h2 : x.length+H x≤(x.length+H x)^2+1 := by
    rw [Nat.pow_two]
    rcases Nat.eq_zero_or_pos (x.length+H x) with h0|hp
    · omega
    · exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_succ _)
  generalize x.length+H x=n at h1 h2 ⊢
  have h3 := Nat.mul_le_mul_left c h2
  rw [Nat.mul_add,Nat.mul_one] at h3
  omega

/-- Reduction of the quadratic form to per-facet and per-vertex quadratic bounds. -/
theorem size_bounds_quad_of_facet_bounds (cD dD cE dE cC dC : Nat)
    (hfacet : ∀ x src o (H : W → Nat), BinarySource.parse x=some src → reference H x=some o →
      ∀ f, f∈o.facets → FacetBound (cD*(x.length+H x)^2+dD) (cE*(x.length+H x)^2+dE) f)
    (hbits : ∀ x src o (H : W → Nat), BinarySource.parse x=some src → reference H x=some o →
      ∀ v, v<vertexCount o → ratBits (refPoint o v).x≤cC*(x.length+H x)^2+dC ∧
        ratBits (refPoint o v).y≤cC*(x.length+H x)^2+dC ∧ ratBits (refPoint o v).z≤cC*(x.length+H x)^2+dC) :
    SizeBoundsQuadStatement := by
  refine ⟨cE+cD+cC,dE+dD+dC,?_⟩
  intro x src o H hx hr
  obtain ⟨p,hp,_,_,_,_,hcert,_⟩ := reference_spec H x src hx
  have e : o=p := Option.some.inj (hr.symm.trans hp)
  subst e
  have hc := certificate_le o.facets o.certificate _ _ hcert (hfacet x src o H hx hr)
  have hv := Cv_le o _ (hbits x src o H hx hr)
  rw [Nat.add_mul,Nat.add_mul]
  omega

end ConvexUnfolding.SectionI.Con

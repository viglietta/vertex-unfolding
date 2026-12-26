import Bridge.Net
import Bridge.Space
import ConvexUnfolding.Nets.Strong.StrongVerifier

namespace Bridge.Verifier
open SingleCut Complexity ConvexUnfolding ConvexUnfolding.SectionI.Strong
open CountingBridge

def query (input mask : Word) : Word :=
  pairWords input (padMask (3 * input.length) mask)

theorem query_length (input mask : Word) (h : mask.length ≤ 3 * input.length) :
    (query input mask).length = 5 * input.length + 1 := by
  rw [query, pairWords_length, padMask_length _ _ h]
  omega

def padded (rule : Rule) (input witness : Word) : Bool :=
  match rule with
  | .weak => BinaryTarget.acceptsPadded input witness
  | .strict => StrongTarget.acceptsPadded input witness

variable {m : Nat} {input : Word} {M : MaskAdapter.Mesh}

theorem padding (rule : Rule) (parse : BinaryTarget.parseMesh input = some M)
    (size : m = M.edges.length) (a : Masks.Mask m) :
    padded rule input (padMask (3 * input.length) (hinges a)) = true ↔
      valid rule input a = true := by
  have len : (hinges a).length = M.edges.length := (hingeCount a).trans size
  cases rule with
  | weak =>
    rw [padded, BinaryTarget.accepted_padded_unique]
    simp only [valid, BinaryTarget.accepts, parse]
    constructor
    · rintro ⟨M',hm,w,hw,v,hp⟩
      have e := Option.some.inj hm
      subst M'
      rw [padMask_injective _ _ len hw hp]
      exact v
    · exact fun h => ⟨M,rfl,hinges a,len,h,rfl⟩
  | strict =>
    rw [padded, StrongTarget.accepted_padded_unique]
    simp only [valid, StrongTarget.accepts, parse]
    constructor
    · rintro ⟨M',hm,w,hw,v,hp⟩
      have e := Option.some.inj hm
      subst M'
      rw [padMask_injective _ _ len hw hp]
      exact v
    · exact fun h => ⟨M,rfl,hinges a,len,h,rfl⟩

theorem registered (rule : Rule) :
    ∃ D : Machine, PolynomialTimeMachine D ∧
      ∀ bits witness, Accepts D (pairWords bits witness) ↔ padded rule bits witness = true := by
  have transducer : ∃ f, PolyTime f ∧
      ∀ bits witness, (f (pairWords bits witness)).headD false = padded rule bits witness := by
    cases rule with
    | weak => exact ⟨_,SectionG.VerifierFinal.V_assembly⟩
    | strict => exact ⟨_,StrongVerifier.VS_assembly⟩
  obtain ⟨f,clock,eq⟩ := transducer
  obtain ⟨D,time,spec⟩ := SectionF.RegisteredBitDecision.decision_of_polyTime f clock
  exact ⟨D,time,fun bits witness => by rw [spec,eq]⟩

theorem checked (rule : Rule) :
    ∃ D : Machine, PolynomialTimeMachine D ∧ TapeSpace.PolynomialSpaceMachine D ∧
    ∀ {bits : Word} {mesh : MaskAdapter.Mesh} {k : Nat},
      BinaryTarget.parseMesh bits = some mesh → k = mesh.edges.length →
      ∀ x : Masks.Mask k,
        (query bits (hinges x)).length = 5 * bits.length + 1 ∧
        (Accepts D (query bits (hinges x)) ↔ Net Rat rule bits x) := by
  obtain ⟨D,time,spec⟩ := registered rule
  refine ⟨D,time,TapeSpace.of_time time,?_⟩
  intro bits mesh k parse size x
  have bound := BinaryTarget.parseMesh_edge_bound _ _ parse
  refine ⟨query_length _ _ (by rw [hingeCount,size]; exact bound),?_⟩
  rw [query, spec, padding rule parse size, net_iff Rat]

theorem fixed_width (rule : Rule) :
    ∃ (D : Machine) (c k : Nat), PolynomialTimeMachine D ∧
    ∀ {bits : Word} {e : Nat} (start : Masks.Mask e),
      valid rule bits start = true →
      ∀ x : Masks.Mask e,
        valid rule bits x = true ↔
        ∃ t, (boundedRun D (powerBound c k (5 * bits.length + 1)) t
          (query bits (hinges x))).Accepted := by
  obtain ⟨D,time,space,checks⟩ := checked rule
  obtain ⟨c,k,lim⟩ := TapeSpace.power_width space
  refine ⟨D,c,k,time,?_⟩
  intro bits e start hs x
  obtain ⟨mesh,parse,size,_⟩ := (net_iff Rat rule bits start).mp hs
  obtain ⟨len,check⟩ := checks parse size x
  rw [net_iff Rat, ← check, TapeSpace.accepts_iff_window lim, len]

end Bridge.Verifier

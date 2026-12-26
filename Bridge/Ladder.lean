import Bridge.LadderStart
import Bridge.LadderFiber
import Bridge.LadderJoint

namespace Bridge.Ladder
open Complexity SAT ThreeSAT ChainThreeSAT SingleCut SourceFlip

theorem carry {n : Nat} {F : CNF} (small : CNFBelow n F) {x y : Assignment}
    (path : Reach (Safe F) x y) {a : Assignment} (base : AgreesBelow n a x)
    (good : evalCNF a (chainCNF n F) = true) :
    ∃ z, Reach (SourceFlip.Step (chainCNF n F)) a z ∧ AgreesBelow n z y := by
  induction path generalizing a with
  | refl => exact ⟨a,.refl _,base⟩
  | @step x y z h _ ih =>
    let b : Assignment := fun i => if i < n then y i else a i
    have same : ∀ i, n ≤ i → a i = b i := by
      intro i hi; simp [b,show ¬ i < n by omega]
    have next : AgreesBelow n b y := fun i hi => by simp [b,hi]
    have common : Common F a b := by
      intro c hc
      obtain ⟨l,hl,lx,ly⟩ := h.2 c hc
      refine ⟨l,hl,?_,?_⟩
      · simpa only [evalLiteral,base _ (small c hc l hl)] using lx
      · simpa only [evalLiteral,next _ (small c hc l hl)] using ly
    obtain ⟨u,v,P,hu,hv⟩ := joint small same common
    have fix := fiber small P.left P.highL good hu
    have head : SourceFlip.Step (chainCNF n F) u v := by
      obtain ⟨i,bit⟩ := h.1
      refine ⟨hu,hv,i,?_⟩
      intro j hj
      rcases Nat.lt_or_ge j n with low|high
      · rw [← P.left j low,← P.right j low,base j low,next j low,bit j hj]
      · exact P.same j high
    obtain ⟨t,r,eq⟩ := ih (fun i hi => (P.right i hi).symm.trans (next i hi)) hv
    exact ⟨t,fix.trans (.step head r),eq⟩

theorem lift {n : Nat} {F : CNF} (small : CNFBelow n F) (cold : Cold F)
    {y : Assignment} (path : Reach (Safe F) zero y) :
    ∃ z, Reach (SourceFlip.Step (chainCNF n F)) (heads (chainCNF n F)) z ∧ AgreesBelow n z y :=
  carry small path (fun _ hi => heads_below F hi) (initial small cold)

end Bridge.Ladder

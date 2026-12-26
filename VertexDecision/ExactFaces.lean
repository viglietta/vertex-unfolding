import VertexDecision.ExactPoints

noncomputable section
namespace VertexDecision
open Flare Lock Lock.Plate
open scoped Classical

namespace rationalList

variable {x y z : V2} {s t : ℝ}

theorem middleQ (a : ScalarQ s) (p : rational2 x) (q : rational2 y) (i : Bool) :
    rationalList (Lock.Plate.middle s x y i) := by
  cases i <;> simp only [Lock.Plate.middle,Bool.false_eq_true,ite_true,ite_false,cons,nil,and_true]
  · exact ⟨bendQ a (.div .one .three) p q,bendQ a (.div .two .three) p q⟩
  · exact bendQ a (.div .one .two) p q

theorem tipQ (a : ScalarQ s) (p : rational2 x) (q : rational2 y) (r : rational2 z) (i : Bool) :
    rationalList (tip s x y z i) := by
  simp only [tip,append,cons,nil,and_true,p,q,r,(extra a p q i).2,(extra a q r i).1]

set_option maxHeartbeats 450000 in
theorem frontier (a : ScalarQ s) (l : rational2 (leftEnd s .station))
    (r : rational2 (rightEnd s .station)) (f : Front)
    (h : match f with | .test k m => ScalarQ k ∧ ScalarQ m | _ => True) :
    rationalList (front s f) := by
  cases f with
  | test k m =>
    obtain ⟨u,v⟩ : ScalarQ k ∧ ScalarQ m := h
    simp only [front,append,cons,nil,and_true]
    refine ⟨⟨middleQ a r ?_ false,?_,?_⟩,middleQ a ?_ l false⟩
    all_goals scalar_closure
  | tether =>
    simp only [front,append]
    refine ⟨⟨middleQ a r ?_ false,tipQ a ?_ ?_ ?_ true⟩,middleQ a ?_ l false⟩
    all_goals scalar_closure
  | jaw u v =>
    cases u <;> cases v <;> simp only [front,append,ite_true,ite_false,Bool.false_eq_true]
    all_goals refine ⟨⟨middleQ a r ?_ _,tipQ a ?_ ?_ ?_ _⟩,middleQ a ?_ l _⟩
    all_goals scalar_closure

theorem stationQ (a : ScalarQ s) (o : Bool) (f : Front)
    (h : match f with | .test k m => ScalarQ k ∧ ScalarQ m | _ => True) :
    rationalList (station s o f) := by
  have l : rational2 (leftEnd s .station) := by simp only [leftEnd,slope]; scalar_closure
  have r : rational2 (rightEnd s .station) := by simp only [rightEnd,slope]; scalar_closure
  have y : rational2 (short s) := by unfold short; scalar_closure
  have u := (extra a l (startQ a o) o).2
  have v := (extra a y r true).1
  simp only [station,append,cons,nil,l,u,rearQ a,v,r,frontier a l r f h,and_self]

theorem tipTile (a : ScalarQ s) (b : ScalarQ t) : rationalList (0 :: rim s t) := by
  simp only [rim,cons,nil,and_true]
  repeat' apply And.intro
  all_goals scalar_closure

theorem halfway (a : ScalarQ t) (p : rational2 x) (q : rational2 y) : rational2 (next t x y) := by
  unfold next
  refine rational2.sub (rational2.smul ?_ (p.add q)) (rational2.smul ?_ (q.sub p).ortho)
  all_goals scalar_closure

theorem linkQ (a : ScalarQ t) : rationalList (0 :: link t) := by
  simp only [link,cons,nil,and_true]
  repeat' first | apply halfway a | apply And.intro
  all_goals (try simp only [lower,upper,E])
  all_goals scalar_closure

theorem barQ (a : ScalarQ t) : rationalList (0 :: bar t) := by
  simp only [bar,cons,nil,and_true]
  repeat' first | apply halfway a | apply And.intro
  all_goals (try simp only [lower,upper,thin,E])
  all_goals scalar_closure

theorem pendantQ (a : ScalarQ t) : rationalList (0 :: pendant t) := by
  simp only [pendant,cons,nil,and_true,trim,E,N]
  repeat' apply And.intro
  all_goals scalar_closure

end rationalList

namespace Trace.Build

def Descriptor.exact : Descriptor → Prop
  | .station _ (.test k m) => ScalarQ k ∧ ScalarQ m
  | _ => True

theorem Descriptor.exact_list {s : ℝ} {d : Descriptor} (a : ScalarQ s) (h : d.exact) :
    rationalList (d.outlineAt s) := by
  have b : ScalarQ (delta s) := by unfold delta; scalar_closure
  cases d with
  | tile i j k l => exact rationalList.ordinaryQ a _ _ _ _
  | station own f =>
    apply rationalList.stationQ a own f
    cases f <;> exact h
  | link => exact rationalList.linkQ (b.pow 2)
  | plank _ => exact rationalList.barQ (b.pow 2)
  | pendant => exact rationalList.pendantQ b

theorem sheet_exact {s : ℝ} {U : Type} {D : U → Descriptor}
    (a : ScalarQ s) (h : ∀ u, (D u).exact) (x : U ⊕ Tags D) : rationalList (sheet D s x) := by
  cases x with
  | inl u => exact Descriptor.exact_list a (h u)
  | inr t =>
    have b : ScalarQ (delta s) := by unfold delta; scalar_closure
    exact rationalList.tipTile (.mul .two a) (b.pow 2)

end Trace.Build
end VertexDecision

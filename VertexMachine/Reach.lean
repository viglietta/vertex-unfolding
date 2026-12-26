import VertexMachine.Iteration
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A : Type} {w : A → Word}
    {X : A → Type} [∀ x, DecidableEq (X x)]
    {l : (x : A) → List (X x)} {c : (x : A) → X x → Word}
    {a b : (x : A) → X x}

theorem sameCode (inj : ∀ x, Function.Injective (c x))
    (p : Fast w fun x => c x (a x)) (q : Fast w fun x => c x (b x)) :
    Bit w fun x => decide (a x = b x) := by
  refine (p.eq q).change fun x => ?_
  dsimp only
  simp only [(inj x).eq_iff]

theorem occurs (inj : ∀ x, Function.Injective (c x)) (r : Rows w l c)
    (p : Fast w fun x => c x (a x)) :
    Bit w fun x => (l x).contains (a x) := by
  have t := Rows.any r (d:=fun x i => decide (a x = i))
    (fun j z e q => sameCode (c:=fun b => c (j b)) (a:=fun b => a (j b))
      (b:=z) (fun _ => inj _) (p.via j e) q)
  refine t.change fun x => ?_
  congr 1
  rw [Bool.eq_iff_iff,List.any_eq_true,List.contains_iff_mem]
  simp

open VertexDecision.Rim.Search

theorem searchTime (inj : ∀ x, Function.Injective (c x))
    (r : Rows w l c) (p : Fast w fun x => c x (a x)) (q : Fast w fun x => c x (b x))
    {edge : (x : A) → X x → X x → Bool}
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i k : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Fast v (fun x => c (j x) (k x)) → Bit v (fun x => edge (j x) (i x) (k x))) :
    Bit w fun x => test (l x) (edge x) (a x) (b x) := by
  let state (x : A) (i : ℕ) := visit (l x) (edge x) (a x) i
  apply occurs (c:=c) (a:=b) (l:=fun x => state x (l x).length) inj _ q
  apply iterateBounded (value:=fun x k => encodeList ((state x k).map (c x)))
    (Rows.size r) r (p.pair (Fast.const []))
  · intro x i
    dsimp [state,visit]
    exact filter_budget _ _ _
  intro B v j k e t
  have old : Rows v (fun x => state (j x) (k x)) (fun x => c (j x)) := t
  dsimp only [state,visit]
  apply Rows.filter (Rows.via r j e)
  intro C u z y h d
  apply bor
  · exact occurs (c:=fun x => c (j (z x))) (a:=y) (fun _ => inj _) (Rows.via old z h) d
  · apply Rows.any (Rows.via old z h)
    intro D v m i f g
    exact s (fun x => j (z (m x))) i (fun x => y (m x)) ((e.via z h).via m f) g (d.via m f)

end
end VertexMachine

import VertexMachine.PaintCut
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision Cap Cap.Patch Cap.Patch.Select
namespace VertexMachine.Paint
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
open Board (sum prod Small)
open Param (XY constant)
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}
  {V T P I J : A → Type}
  {v : ∀ x, V x → Word} {t : ∀ x, T x → Word} {p : ∀ x, P x → Word}
  {e : ∀ x, I x → Word} {f : ∀ x, J x → Word}
  {q : ∀ x, Recipe (V x) (T x) (P x) (I x) (m x)} {h : ∀ x, Header (V x) (T x) (P x)}
variable {a b g : A → ℚ} {z : A → Select.Input} {xs : A → List ℚ}
  {s : A → Script} {k : A → Cut}

theorem runT (h : InputT w z) (t : RList w xs) :
    ScriptT w (fun x => (z x).run (xs x)) := by
  have a := left h
  have b := left (right h)
  have c := left (right (right h))
  have m := right (right (right h))
  have s := freshT a b (pushQ c (xs:=fun _ => []) (Fast.const []))
  have p := lerpT a b s
  have r := pushQ a (pushQ b (pushQ c t))
  have j := freshT p c r
  have D := lerpT p c j
  have W0 := freshT D c (pushQ D r)
  have W := branchQ m D (lerpT D c W0)
  have Z0 := freshT W c (pushQ W (pushQ D t))
  have Z := branchQ m D (lerpT W c Z0)
  have U0 := freshT D a (pushQ W (pushQ Z t))
  have U := lerpT D a U0
  have V0 := freshT D b (pushQ W (pushQ U (pushQ Z t)))
  have V := lerpT D b V0
  have st := pushQ V (pushQ U (pushQ Z t))
  have X0 := freshT W U st
  have X := lerpT W U X0
  have Y0 := freshT W V (pushQ X st)
  exact s.pair (j.pair (U0.pair (V0.pair (W0.pair (X0.pair (Y0.pair Z0))))))

theorem markT (h : InputT w z) (g : ScriptT w s) (i : Row) :
    Qval w (fun x => (z x).mark (s x) i) := by
  have a := left h
  have b := left (right h)
  have c := left (right (right h))
  have m := right (right (right h))
  have p := lerpT a b (left g)
  have D := lerpT p c (left (right g))
  have U := lerpT D a (left (right (right g)))
  have V := lerpT D b (left (right (right (right g))))
  have leaf := right (right (right (right g)))
  have W := branchQ m D (lerpT D c (left leaf))
  have X := lerpT W U (left (right leaf))
  have Y := lerpT W V (left (right (right leaf)))
  have Z := branchQ m D (lerpT W c (right (right (right leaf))))
  rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i with rfl|rfl|rfl|rfl|rfl
  · exact X
  · exact U
  · exact Z
  · exact V
  · exact Y

theorem cut_size (k : Cut) : (cut k).length ≤ 3*k.n+1 := by
  simp only [cut,pairWords_length,key,rep,List.length_replicate]
  have := k.i.isLt;omega

theorem run_size (z : Select.Input) (xs : List ℚ) :
    (script (z.run xs)).length ≤ 60*(xs.length+6) := by
  let s := z.run xs
  have cert : ∀ k : Cut, k.n ≤ xs.length+5 → (cut k).length ≤ 3*(xs.length+5)+1 := by
    intro k h
    have := cut_size k;omega
  have a := cert s.side (by change 2 ≤ _;omega)
  have b := cert s.toward (by change xs.length+4 ≤ _;omega)
  have c := cert s.u (by change xs.length+3 ≤ _;omega)
  have d := cert s.v (by change xs.length+4 ≤ _;omega)
  have e := cert s.w (by exact le_rfl)
  have f := cert s.x (by change xs.length+4 ≤ _;omega)
  have g := cert s.y (by exact le_rfl)
  have h := cert s.z (by change xs.length+3 ≤ _;omega)
  change (script s).length ≤ _
  simp only [script,pairWords_length]
  omega

theorem batch_size {I : Type} [DecidableEq I] (F : I → Select.Input) (xs : List ℚ)
    (steps : List I) (i : I) :
    (script (batch F xs steps i)).length ≤ 60*(xs.length+5*steps.length+6) := by
  induction steps with
  | nil => simpa only [batch,List.length_nil,mul_zero,Nat.add_zero] using run_size (F i) xs
  | cons j l ih =>
    rw [batch,List.length_cons]
    by_cases e : i=j
    · subst i
      rw [Function.update_self]
      have h := run_size (F j) (banned F xs l (batch F xs l))
      rw [banned_length] at h
      omega
    · rw [Function.update_of_ne e]
      omega


end
end VertexMachine.Paint

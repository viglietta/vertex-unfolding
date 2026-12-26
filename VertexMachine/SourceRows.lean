import VertexMachine.SourceInterface
import VertexMachine.Board
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.RealSystem
namespace VertexMachine.Source
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}

open Board (concat block sum prod)

theorem pair_inj {a b e f : Word} (p : pairWords a b = pairWords e f) : a = e ∧ b = f :=
  ⟨by simpa only [firstWord_pair] using congrArg firstWord p,
   by simpa only [secondWord_pair] using congrArg secondWord p⟩

theorem sum_inj {S T : Type} {p : S → Word} {q : T → Word}
    (s : Function.Injective p) (t : Function.Injective q) :
    Function.Injective (sum p q) := by
  rintro (a|b) (c|d) <;> simp [sum,s.eq_iff,t.eq_iff]

theorem prod_inj {S T : Type} {p : S → Word} {q : T → Word}
    (s : Function.Injective p) (t : Function.Injective q) :
    Function.Injective (prod p q) := by
  intro a b eq
  have h := pair_inj eq
  exact Prod.ext (s h.1) (t h.2)

theorem key_inj {n : ℕ} : Function.Injective (key (k:=n)) := by
  intro i j eq
  exact Fin.ext (by simpa only [key,rep,List.length_replicate] using congrArg List.length eq)

def field {T : Type} [Fintype T] (x : T) := key (Fintype.equivFin T x)
theorem field_inj {T : Type} [Fintype T] : Function.Injective (field (T:=T)) :=
  key_inj.comp (Fintype.equivFin T).injective

theorem append {r : (x : A) → List (X x)} (p : Rows w l c) (q : Rows w r c) :
    Rows w (fun x => l x ++ r x) c :=
  (Fast.cat p q).change fun _ => by rw [List.map_append,concat]

theorem push {i : (x : A) → X x} (p : Fast w (fun x => c x (i x))) (q : Rows w l c) :
    Rows w (fun x => i x :: l x) c := p.pair q

theorem bind {f : (x : A) → X x → List (Y x)} (p : Rows w l c)
    (q : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Rows v (fun x => f (j x) (i x)) (fun x => d (j x))) :
    Rows w (fun x => (l x).flatMap (f x)) d := by
  have z := Rows.transform p (d:=fun x i => encodeList ((f x i).map (d x))) q
  exact (Rows.collect z).change fun _ => block _ _ _

theorem merged (p : Rows w l c) (q : Rows w r d) :
    Rows w (fun x => Restrict.merge (l x) (r x)) (fun x => sum (c x) (d x)) := by
  have a := Rows.transform p (d:=fun x i => false::c x i) (fun _ _ _ h => (Fast.const [false]).cat h)
  have b := Rows.transform q (d:=fun x i => true::d x i) (fun _ _ _ h => (Fast.const [true]).cat h)
  apply Fast.change (a.cat b)
  intro x
  simp only [Restrict.merge,List.map_append,List.map_map,Function.comp_def,sum,concat]

theorem crossed (p : Rows w l c) (q : Rows w r d) :
    Rows w (fun x => Restrict.cross (l x) (r x)) (fun x => prod (c x) (d x)) := by
  unfold Restrict.cross
  apply bind p
  intro B v j i e h
  apply Fast.change (Rows.transform (Rows.via q j e)
    (d:=fun x b => pairWords (c (j x) (i x)) (d (j x) b))
    (fun k _ hv hd => (h.via k hv).pair hd))
  intro x
  simp only [List.map_map,Function.comp_def,prod]

theorem index [∀ x, DecidableEq (X x)] (p : Rows w l c)
    (inj : ∀ x, Function.Injective (c x)) (i : (x : A) → X x)
    (v : Fast w (fun x => c x (i x))) :
    Len w (fun x => (l x).idxOf (i x)) := by
  have t : Rows w l (fun x y => [decide (i x ≠ y)]) := by
    apply Rows.transform p
    intro B v' j k e h
    apply (((v.via j e).eq h).branch (Fast.const [false]) (Fast.const [true])).change
    intro x
    by_cases b : i (j x) = k x <;> simp [(inj _).eq_iff,b]
  apply changeNat (Rows.collect t).tally
  intro x
  induction l x with
  | nil => rfl
  | cons y ys ih =>
    rw [List.flatMap_cons,List.idxOf_cons]
    by_cases b : i x = y
    · subst y
      simp [Bloom.Search.Binary.count]
    · simp [b,Ne.symm b,Bloom.Search.Binary.count] at ih ⊢
      exact ih

end
end VertexMachine.Source

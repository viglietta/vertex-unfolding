import VertexMachine.Ascend
import VertexMachine.PrintAngles
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Param
variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ} {p q : A → ℚ}
open Dyadic

open Scan
set_option linter.unusedSectionVars false
variable {V : A → Type} [∀ x, DecidableEq (V x)] {e : ∀ x, V x → Word}
   {r y : ∀ x, V x} {parent : ∀ x, V x → V x}

def history {D : Type} (e : D → Word) (s : D × List D) :=
  pairWords (e s.1) (encodeList (s.2.map e))

theorem historySize {D : Type} [DecidableEq D] (e : D → Word) (o : D) (f : D → D)
    (v : D) (m : ℕ) (b : ∀ i, 2*(e i).length+1 ≤ m) (k : ℕ) :
    (history e (ascend o f v k)).length ≤ m*(k+1) := by
  induction k with
  | zero => simpa [history,ascend,encodeList,pairWords_length] using b v
  | succ k ih =>
    rw [ascend, Nat.mul_succ]
    dsimp only
    split
    · omega
    · unfold history at ih ⊢
      simp only [List.map_cons,encodeList,pairWords_length] at ih ⊢
      have := b (f (ascend o f v k).1)
      omega

theorem ascendT {l : ∀ i, List (V i)} (u : Rows w l e) (all : ∀ i x, x ∈ l i)
    (inj : ∀ i, Function.Injective (e i)) (o : Fast w fun i => e i (r i))
    (p : Maps w e e parent) (t : Len w n) (c : Fast w fun i => e i (y i)) :
    Rows w (fun i => (ascend (r i) (parent i) (y i) (n i)).2) e := by
  let g i j := ascend (r i) (parent i) (y i) j
  have fast : Fast w fun i => history (e i) (g i (n i)) := by
    apply iterateFor (value:=fun i j => history (e i) (g i j)) t
      (u.len.mul (t.add (Len.const 1))) (c.pair (Fast.const []))
    · intro i k h
      simp only [rep,List.length_replicate]
      apply (historySize (e i) (r i) (parent i) (y i)
        _ (fun x => edgeLimit _ _ (all i x)) (k+1)).trans
      exact Nat.mul_le_mul_left _ (by omega)
    intro B v j k _ a z
    have d := left z
    have b := p.call j _ a d
    have q := sameT (fun i => inj (j i)) d (o.via j a)
    refine (q.branch z (b.pair z)).change fun x => ?_
    simp only [g,decide_eq_true_eq]
    conv => rhs; rw [ascend]
    dsimp only
    split <;> rfl
  exact right fast

theorem sumFin {f : ∀ i, Fin (n i) → ℚ} (t : Len w n)
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → Fin (n (j x))),
      Fast v (fun x => w (j x)) → Ix v i → Qval v (fun x => f (j x) (i x))) :
    Qval w fun x => ∑ i, f x i := by
  have b := Rows.transform (enum t) (d:=fun x i => ratWord (f x i)) s
  refine (sumQ (f:=f) b).change fun x => congrArg ratWord ?_
  dsimp only
  rw [← List.ofFn_eq_map,List.sum_ofFn]

theorem bandsT [∀ i, Fintype (V i)] {turn : ∀ i, V i → ℚ}
    (u : Print.All w e) (inj : ∀ i, Function.Injective (e i)) (o : Fast w fun i => e i (r i))
    (p : Maps w e e parent) (z : Maps w e (fun _ => ratWord) turn)
    (d : Qval w q) (t : Len w n) (c : Fast w fun i => e i (y i)) :
    XY w fun i => bands (r i) (parent i) (turn i) (q i) (n i) (y i) := by
  obtain ⟨l,ls,all⟩ := u
  have b := ascendT ls (fun i x => (all i x).mpr (Finset.mem_univ _)) inj o p t c
  simp only [bands_formula]
  constructor
  · apply sumFin (Rows.size b)
    intro B v j i h a
    exact divQ (z.call j _ h (Rows.pick (Rows.via b j h) i a)) (powerT (d.via j h) a)
  · exact divQ (constant 1) (powerT d (Rows.size b))

end Param
end
end VertexMachine

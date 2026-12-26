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

open SectionF.RegisteredIteration
variable {A : Type} {w : A → Word} {n : A → ℕ}
theorem iterateFor {value : A → ℕ → Word} {budget : A → Word}
    (count : Len w n) (limit : Fast w budget) (start : Fast w (fun x => value x 0))
    (size : ∀ x i, i < n x → (value x (i+1)).length ≤ (budget x).length)
    (step : ∀ {B : Type} {u : B → Word} (j : B → A) (k : B → ℕ), (∀ x, k x < n (j x)) →
      Fast u (fun x => w (j x)) → Fast u (fun x => value (j x) (k x)) →
      Fast u (fun x => value (j x) (k x+1))) :
    Fast w fun x => value x (n x) := by
  let ctx (x : A) := pairWords (w x) (budget x)
  let frame (x : A) (i : ℕ) := pairWords (ctx x) (value x i)
  let codes (p : Σ x, Fin (n x)) := frame p.1 p.2.val
  have q : Fast codes codes := Fast.self _
  obtain ⟨g,p,e⟩ := step (u:=codes) Sigma.fst (fun i => i.2.val) (fun i => i.2.isLt) (left (left q)) (right q)
  have run (x : A) (k : ℕ) (le : k ≤ n x) : iter (clip g) k (frame x 0) = frame x k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iter_succ_outer,ih (by omega),clip,show g (frame x k) = value x (k+1) from e ⟨x,⟨k,le⟩⟩]
      unfold frame
      rw [firstWord_pair,List.take_of_length_le (by
        unfold ctx;rw [pairWords_length];have := size x k le;omega)]
  have t := (((((Fast.self w).pair limit).pair start).pair count).call (clip_cost p)).call
    secondWord_polyTime
  refine t.change fun x => ?_
  rw [iterateWord_pair,show (rep (n x)).length = n x from List.length_replicate]
  change secondWord (iter (clip g) (n x) (frame x 0)) = _
  rw [run _ _ le_rfl]
  unfold frame
  rw [secondWord_pair]


end
end VertexMachine

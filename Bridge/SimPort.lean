import Bridge.PortWriteBase
import Bridge.SourceFlip

namespace Bridge.Sim
open Complexity SingleCut SingleCut.Marked PortWrite

private def crop (F : SAT.CNF) (x : SAT.Assignment) (i : Fin (n F)) := x i.val

private def extend (F : SAT.CNF) (x : Fin (n F) → Bool) (j : Nat) :=
  if h : j < n F then x ⟨j,h⟩ else start F j

private theorem read_extend (F : SAT.CNF) (x : Fin (n F) → Bool) (j : Fin (n F)) :
    x j = extend F x j.val := by
  simp [extend,j.isLt]

private theorem crop_path (F : SAT.CNF) (h : Good F) {x y : SAT.Assignment}
    (p : Reach (SourceFlip.Step F) x y) :
    Reach (Flip (valid (nodes F))) (crop F x) (crop F y) := by
  refine Reach.lift (crop F) ?_ p
  rintro u v ⟨left,right,i,fix⟩
  by_cases e : crop F u = crop F v
  · exact e ▸ Reach.refl _
  by_cases small : i < n F
  · have different : u i ≠ v i := by
      intro eq
      apply e
      funext j
      by_cases he : j.val = i
      · exact show u j.val = v j.val by rw [he,eq]
      · exact fix _ he
    exact .single ⟨(valid_iff F h _ u (fun _ => rfl)).mpr left,
      (valid_iff F h _ v (fun _ => rfl)).mpr right,⟨i,small⟩,different,
      fun j hj => fix _ (fun same => hj (Fin.ext same))⟩
  · exact (e (funext fun j => fix j.val (by omega))).elim

private theorem extend_path (F : SAT.CNF) (h : Good F) {x y : Fin (n F) → Bool}
    (p : Reach (Flip (valid (nodes F))) x y) :
    Reach (SourceFlip.Step F) (extend F x) (extend F y) := by
  refine Reach.lift (extend F) ?_ p
  rintro u v ⟨left,right,i,_,fix⟩
  refine .single ⟨(valid_iff F h _ _ (read_extend F u)).mp left,
    (valid_iff F h _ _ (read_extend F v)).mp right,i.val,?_⟩
  intro j hj
  unfold extend
  split
  · exact fix _ (fun same => hj (congrArg Fin.val same))
  · rfl

theorem port_iff (F : SAT.CNF) (h : PortWrite.Good F)
    (ok : SAT.evalCNF (PortWrite.start F) F = true) (m : PortWrite.start F 0 = false) :
    (PortWrite.input F h ok).canReverse ↔
      ∃ z, Reach (SourceFlip.Step F) (PortWrite.start F) z ∧ z 0 = true := by
  let mark : Fin (n F) := ⟨0,Nat.zero_lt_succ _⟩
  constructor
  · rintro ⟨y,p,hy⟩
    have s : extend F (crop F (start F)) = start F := by
      funext i
      simp [extend,crop]
    refine ⟨extend F y,?_,?_⟩
    · rw [← s]
      exact extend_path F h p
    · change y mark ≠ start F 0 at hy
      rw [m] at hy
      exact (read_extend F y mark).symm.trans (by simpa using hy)
  · rintro ⟨z,p,hz⟩
    refine ⟨crop F z,crop_path F h p,?_⟩
    change z 0 ≠ start F 0
    simp [hz,m]

open ChainThreeSAT

private theorem nonempty_end (n : Nat) (c : SAT.Clause) : [] ∉ chainEnd n c := by
  induction c generalizing n with
  | nil => simp [chainEnd]
  | cons l c ih => simp [chainEnd,ih,implicationClause]

theorem chain_good (n : Nat) (f : SAT.CNF) : PortWrite.Good (ChainThreeSAT.chainCNF n f) := by
  refine ⟨chainCNF_three n f,?_⟩
  suffices no : [] ∉ chainCNF n f from fun _ mem eq => no (eq ▸ mem)
  induction f generalizing n with
  | nil => simp [chainCNF]
  | cons c f ih => simp [chainCNF,chainClause,ih,nonempty_end]

end Bridge.Sim

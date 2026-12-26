import Bridge.Verifier
import Complexity.StackPair

namespace Bridge.Wire
open Complexity SingleCut ConvexUnfolding CountingBridge SectionI.Strong
open Masks

abbrev Width (bits : Word) := 3*bits.length
def test (r : Rule) (bits : Word) (a : Mask (Width bits)) :=
  Verifier.padded r bits (hinges a)

variable {m k : Nat} {M : MaskAdapter.Mesh} {bits : Word} {r : Rule}

def pad (k : Nat) (a : Mask m) : Mask k :=
  fun i => if hi : i.val < m then a ⟨i.val,hi⟩ else true

def trim (size : m ≤ k) (a : Mask k) : Mask m :=
  fun i => a (Fin.castLE size i)

theorem left (size : m ≤ k) (a : Mask m) : trim size (pad k a) = a := by
  funext i
  simp [trim,pad]

theorem packed (size : m ≤ k) (a : Mask m) :
    hinges (pad k a) = padMask k (hinges a) := by
  apply List.ext_getElem
  · rw [hingeCount,padMask_length _ _ ((hingeCount a).symm ▸ size)]
  intro i hi h
  unfold padMask
  by_cases small : i < m
  · refine Eq.trans ?_ (List.getElem_append_left (as := hinges a) (i := i)
      (bs := List.replicate (k - (hinges a).length) false)
      (by rw [hingeCount];exact small) (h' := h)).symm
    simp [hinges,pad,small]
  · refine Eq.trans ?_ (List.getElem_append_right (as := hinges a) (i := i)
      (bs := List.replicate (k - (hinges a).length) false)
      (by rw [hingeCount];omega) (h₂ := h)).symm
    simp [hinges,pad,small]

theorem padded (parse : BinaryTarget.parseMesh bits = some M) (size : m = M.edges.length)
    (a : Mask m) : test r bits (pad (Width bits) a) = true ↔ valid r bits a = true := by
  have le : m ≤ Width bits := size.symm ▸ BinaryTarget.parseMesh_edge_bound _ _ parse
  rw [test,packed le,Verifier.padding r parse size]

theorem shape {a : Mask (Width bits)} (ok : test r bits a = true) :
    ∃ M, BinaryTarget.parseMesh bits = some M ∧ ∃ z : Word, z.length = M.edges.length ∧
      hinges a = padMask (Width bits) z := by
  cases r with
  | weak =>
    obtain ⟨M,x,z,l,_,e⟩ := (BinaryTarget.accepted_padded_unique bits _).mp ok
    exact ⟨M,x,z,l,e⟩
  | strict =>
    obtain ⟨M,x,z,l,_,e⟩ := (StrongTarget.accepted_padded_unique bits _).mp ok
    exact ⟨M,x,z,l,e⟩

theorem exact_mask (parse : BinaryTarget.parseMesh bits = some M)
    (size : m = M.edges.length) (le : m ≤ Width bits) {a : Mask (Width bits)}
    (ok : test r bits a = true) : pad (Width bits) (trim le a) = a := by
  obtain ⟨M',parse',z,l,eq⟩ := shape ok
  have e := Option.some.inj (parse'.symm.trans parse)
  subst M'
  funext i
  by_cases low : i.val < m
  · simp [pad,low,trim]
  have v := hingeAt a i
  rw [eq,padMask,List.getElem?_append_right (by omega),List.getElem?_replicate] at v
  have bound : i.val-z.length < Width bits-z.length := by omega
  simp [bound] at v
  simp [pad,low,v]

private theorem exchange {a b : Mask m} {f : Mask m → Bool} {g : Mask k → Bool}
    (le : m ≤ k) (same : ∀ z, g (pad k z) = true ↔ f z = true) :
    Step g (pad k a) (pad k b) ↔ Step f a b := by
  constructor
  · rintro ⟨p,q,i,j,ai,bi,aj,bj,rest⟩
    have hi : i.val < m := by
      apply Classical.byContradiction
      intro h
      simp [pad,h] at bi
    have hj : j.val < m := by
      apply Classical.byContradiction
      intro h
      simp [pad,h] at aj
    refine ⟨(same _).mp p,(same _).mp q,⟨i.val,hi⟩,⟨j.val,hj⟩,?_,?_,?_,?_,?_⟩
    · simpa [pad,hi] using ai
    · simpa [pad,hi] using bi
    · simpa [pad,hj] using aj
    · simpa [pad,hj] using bj
    · intro u ni nj
      have eu := rest (u.castLE le)
        (fun e => ni (Fin.ext (congrArg (@Fin.val k) e)))
        (fun e => nj (Fin.ext (congrArg (@Fin.val k) e)))
      simpa [pad] using eu
  · rintro ⟨p,q,i,j,ai,bi,aj,bj,rest⟩
    refine ⟨(same _).mpr p,(same _).mpr q,i.castLE le,j.castLE le,?_,?_,?_,?_,?_⟩
    · simpa [pad] using ai
    · simpa [pad] using bi
    · simpa [pad] using aj
    · simpa [pad] using bj
    · intro u ni nj
      by_cases h : u.val < m
      · have eq := rest ⟨u.val,h⟩
          (fun e => ni (Fin.ext (congrArg (@Fin.val m) e)))
          (fun e => nj (Fin.ext (congrArg (@Fin.val m) e)))
        simpa [pad,h] using eq
      · simp [pad,h]

theorem path (r : Rule) (parse : BinaryTarget.parseMesh bits = some M)
    (size : m = M.edges.length) (a z : Mask m) :
    Decision.decidePath (test r bits) (pad (Width bits) a) (pad (Width bits) z) = true ↔
      connected r bits a z = true := by
  have le : m ≤ Width bits := size.symm ▸ BinaryTarget.parseMesh_edge_bound _ _ parse
  have same := fun x : Mask m => padded (r := r) parse size x
  have project : ∀ x y, Step (test r bits) x y → Step (valid r bits) (trim le x) (trim le y) := by
    intro x y step
    apply (exchange le same).mp
    rw [exact_mask parse size le step.1, exact_mask parse size le step.2.1]
    exact step
  rw [connected,Decision.decidePath_iff,Decision.decidePath_iff,same,same]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro walk
    simpa only [left] using Reach.lift (trim le) (fun e => .single (project _ _ e)) walk
  · exact Reach.lift (pad (Width bits)) (fun e => .single ((exchange le same).mpr e))

end Bridge.Wire

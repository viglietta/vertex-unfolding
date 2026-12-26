import VertexDecision.Span
import VertexDecision.OutlineSimple

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Slice
open scoped Classical

variable {V T P : Type} (L : Outline V T P) (low : V → V2) (h : Side T → V2)

def block (s : Side T) : Set V := {L.base s,L.base (turn s),L.base (prev s)}
def LowMesh := ∀ s j, Meet low (L.block s) (L.block j)

theorem block_range (s : Side T) : L.block s = Set.range (fun i => L.base (i,s.2)) := by
  ext v
  simp only [block,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨s.1,rfl⟩
    · exact ⟨(turn s).1,rfl⟩
    · exact ⟨(prev s).1,rfl⟩
  · rintro ⟨i,rfl⟩
    rcases sideTrio (s := s) (j := (i,s.2)) rfl with e|e|e
    · exact .inl (congrArg _ e)
    · exact .inr (.inl (congrArg _ e))
    · exact .inr (.inr (congrArg _ e))

variable {L low h}

theorem same_block {s j : Side T} (e : s.2 = j.2) : L.block s = L.block j := by
  rw [block_range,block_range,e]

theorem block_ne (L : Outline V T P) (s : Side T) :
    L.base s ≠ L.base (turn s) ∧ L.base s ≠ L.base (prev s) ∧
    L.base (turn s) ≠ L.base (prev s) := by
  have p := (by decide : ∀ i : Fin 3, i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2) s.1
  exact ⟨(L.corners s.2).ne p.1,(L.corners s.2).ne p.2.1,(L.corners s.2).ne p.2.2⟩

theorem Simple.missing (simple : L.Simple) (ok : L.Oriented low)
    {s j : Side T} (e : s.2 ≠ j.2) : ¬ L.block s ⊆ L.block j := by
  intro z
  obtain ⟨i,ha⟩ := (L.block_range j) ▸ z (show L.base s ∈ L.block s by simp [block])
  let k := (i,j.2)
  have eq : L.base k = L.base s := ha
  rw [same_block (L := L) (s := j) (j := k) rfl] at z
  have hb := z (show L.base (turn s) ∈ L.block s by simp [block])
  have hc := z (show L.base (prev s) ∈ L.block s by simp [block])
  have diff := block_ne L s
  simp only [block,Set.mem_insert_iff,Set.mem_singleton_iff,eq] at hb hc
  rcases hb with b|b|b
  · exact diff.1 b.symm
  · exact e (show s.2 = k.2 from congrArg Prod.snd (simple.direct s k eq.symm b))
  rcases hc with c|c|c
  · exact diff.2.1 c.symm
  · have p := ok k
    unfold atLow at p
    rw [eq,← c,← b,Slice.reverse] at p
    exact (not_lt.mpr (neg_nonpos.mpr (ok s).le)) p
  · exact diff.2.2 (b.trans c.symm)

theorem arc_node (s : Side T) (i : Fin 3) (k : Atom V T) (e : k ∈ L.arc s i) :
    (∃ b ∈ L.block s, Sum.inl b = k) ∨ ∃ j, s.2 = j.2 ∧ highAtom V j = k := by
  rcases (by decide : ∀ n : Fin 3, n = 0 ∨ n = 1 ∨ n = 2) i with rfl|rfl|rfl <;>
    simp only [arc,arm,wedge,eye,Set.mem_insert_iff,Set.mem_singleton_iff] at e <;>
    rcases e with rfl|rfl|rfl
  all_goals first
    | exact .inl ⟨L.base s,by simp [block],rfl⟩
    | exact .inl ⟨L.base (turn s),by simp [block],rfl⟩
    | exact .inr ⟨s,rfl,rfl⟩
    | exact .inr ⟨turn s,rfl,rfl⟩
    | exact .inr ⟨prev s,rfl,rfl⟩

theorem RingPlan.proper_block (good : L.RingPlan low h) (s : Side T) :
    Proper low (L.block s) :=
  ⟨_,_,_,rfl,(Cell.Balanced.inner (good.inner s)).total.ne'⟩

theorem RingPlan.within {s : Side T} {Q : Set V} (good : L.RingPlan low h)
    (ne : ¬ L.block s ⊆ Q) (i : Fin 3) :
    Span low (L.block s) Q Sum.inl (lay low h) (L.arc s i) := by
  refine ⟨rfl,good.proper_block s,?_,?_⟩
  · intro k m
    rcases arc_node s i k m with ⟨b,mem,rfl⟩|⟨j,ht,rfl⟩
    · exact subset_convexHull _ _ ⟨b,mem,rfl⟩
    rw [same_block ht]
    simp only [block,Set.image_insert_eq,Set.image_singleton]
    exact interior_subset (Cell.Balanced.inner (good.inner j)).interior
  · intro f fl vals k m
    rcases arc_node s i k m with ⟨b,mem,rfl⟩|⟨j,ht,rfl⟩
    · exact Slice.original rfl mem vals
    rw [same_block ht] at ne vals
    have u := center_positive (Y := low) (Cell.Balanced.inner (good.inner j)) ne fl vals
    exact ⟨u.le,fun e => (u.ne' e).elim⟩

theorem RingPlan.meet (good : L.RingPlan low h) (simple : L.Simple) (plan : L.LowMesh low)
    (s j : Side T) (i k : Fin 3) : Meet (lay low h) (L.arc s i) (L.arc j k) := by
  by_cases same : s.2 = j.2
  · exact good.local_pair s same i k
  have oriented : L.Oriented low := fun s => (Cell.Balanced.inner (good.inner s)).total
  have ne := simple.missing oriented same
  have rev := simple.missing oriented (Ne.symm same)
  exact (good.within ne i).meet (good.within rev k) (plan s j) ((good.proper_block s).few ne)

end VertexDecision.Cap.Outline

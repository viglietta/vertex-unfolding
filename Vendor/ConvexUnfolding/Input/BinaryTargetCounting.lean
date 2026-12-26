module

public import ConvexUnfolding.Input.BinaryHullCompleteness
public import ConvexUnfolding.Input.BinaryParserSyntax
public import ConvexUnfolding.Development.MaskTreeBridge
public import ConvexUnfolding.Machines.FixedWitness

/-!
# Binary words, one genuine-edge mask, and exact unique padding

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
This composes the actual executable binary parser/validator, labeled mask
adapter and exact finite counting. It is not a registered machine-time or
global geometric reduction theorem.
-/

@[expose] public section

namespace ConvexUnfolding.BinaryTarget

open CountingBridge

def accepts (bits mask : Word) : Bool :=
  match parseMesh bits with
  | none => false
  | some m => MaskAdapter.check m mask

def acceptsPadded (bits witness : Word) : Bool :=
  match parseMesh bits with
  | none => false
  | some m => paddedCheck m.edges.length (3*bits.length) (MaskAdapter.check m) witness

/-- One count for each literal labeled mask; malformed/invalid words give zero. -/
def count (bits : Word) : Nat :=
  match parseMesh bits with
  | none => 0
  | some m => countWords m.edges.length (MaskAdapter.check m)

/-- An actual language on the registered binary alphabet. Its equality to
the intended real convex-polyhedron language needs the remaining hull and
topological bridge; no complexity classification is asserted here. -/
def language : Complexity.Language := fun bits => ∃mask : Word, accepts bits mask=true

theorem invalid_rejected (bits mask : Word) (h : parseMesh bits=none) : accepts bits mask=false := by
  simp [accepts,h]

theorem invalid_count_zero (bits : Word) (h : parseMesh bits=none) : count bits=0 := by
  simp [count,h]

/-- The input-derived edge bound closes the literal `3*length` padding
instantiation. There is no unchecked witness-size premise. -/
theorem padded_count_eq (bits : Word) :
    countWords (3*bits.length) (acceptsPadded bits)=count bits := by
  cases hm : parseMesh bits with
  | none => simp [acceptsPadded,count,hm,countWords]
  | some m =>
      have he : acceptsPadded bits = paddedCheck m.edges.length (3*bits.length) (MaskAdapter.check m) := by
        funext w
        simp [acceptsPadded,hm]
      rw [he]
      simpa [count,hm] using
        countWords_paddedCheck m.edges.length (3*bits.length)
          (parseMesh_edge_bound bits m hm) (MaskAdapter.check m)

theorem accepted_padded_unique (bits witness : Word) :
    acceptsPadded bits witness=true ↔
      ∃m : MaskAdapter.Mesh, parseMesh bits=some m ∧
        ∃mask : Word, mask.length=m.edges.length ∧ MaskAdapter.check m mask=true ∧
          witness=padMask (3*bits.length) mask := by
  cases hm : parseMesh bits with
  | none => simp [acceptsPadded,hm]
  | some m =>
      simp only [acceptsPadded,hm,paddedCheck_correct,Option.some.injEq]
      constructor
      · rintro ⟨_,mask,hlen,hcheck,hpad⟩
        exact ⟨m,rfl,mask,hlen,hcheck,hpad⟩
      · rintro ⟨m',rfl,mask,hlen,hcheck,hpad⟩
        exact ⟨parseMesh_edge_bound bits m hm,mask,hlen,hcheck,hpad⟩

theorem accepts_mask_length (bits mask : Word) (h : accepts bits mask=true) :
    ∃m : MaskAdapter.Mesh, parseMesh bits=some m ∧ mask.length=m.edges.length := by
  cases hm : parseMesh bits with
  | none => simp [accepts,hm] at h
  | some m =>
      have hc : MaskAdapter.check m mask=true := by simpa [accepts,hm] using h
      exact ⟨m,rfl,((MaskAdapter.check_correct (K:=Rat) m mask).mp hc).2.1.1⟩

theorem count_positive_iff (bits : Word) : 0<count bits ↔ language bits := by
  cases hm : parseMesh bits with
  | none => simp [count,language,accepts,hm]
  | some m =>
      simp only [count,hm,countWords_pos_iff,language,accepts]
      constructor
      · rintro ⟨mask,_,hcheck⟩
        exact ⟨mask,hcheck⟩
      · rintro ⟨mask,hcheck⟩
        exact ⟨mask,((MaskAdapter.check_correct (K:=Rat) m mask).mp hcheck).2.1.1,hcheck⟩

variable {K : Type u} [Lean.Grind.Field K]
variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- The actual binary program is correct for executed hull/mesh validation,
the computed structural route and independent original-face geometry.
The route is deterministic data, never part of the witness. -/
theorem accepts_correct (bits mask : Word) :
    accepts bits mask=true ↔ ∃m : MaskAdapter.Mesh, parseMesh bits=some m ∧
      MaskAdapter.RouteValid m mask (MaskAdapter.traversal m mask) ∧
      MaskAdapter.Geometric (K:=K) m mask := by
  cases hm : parseMesh bits with
  | none => simp [accepts,hm]
  | some m =>
      simp only [accepts,hm,Option.some.injEq]
      constructor
      · intro hc
        have hs := (MaskAdapter.check_correct (K:=K) m mask).mp hc
        exact ⟨m,rfl,hs.2⟩
      · rintro ⟨m',rfl,hr,hg⟩
        exact (MaskAdapter.check_correct (K:=K) m mask).mpr ⟨parseMesh_valid bits m hm,hr,hg⟩

/-- Full mask-to-tree completeness for the total binary program. All traversal
and corner permutation conditions are now derived from the independently
defined retained graph; they are absent from the semantic right-hand side. -/
theorem accepts_iff_tree_geometric (bits mask : Word) :
    accepts bits mask=true ↔ ∃m : MaskAdapter.Mesh, parseMesh bits=some m ∧
      mask.length=m.edges.length ∧ mask.count true+1=m.faces.length ∧
      MaskAdapter.MaskConnected m mask ∧ MaskAdapter.Geometric (K:=K) m mask := by
  cases hm : parseMesh bits with
  | none => simp [accepts,hm]
  | some m =>
      simp only [accepts,hm,Option.some.injEq]
      constructor
      · intro hc
        exact ⟨m,rfl,(MaskAdapter.check_on_valid_mesh (K:=K) m mask
          (parseMesh_valid bits m hm)).mp hc⟩
      · rintro ⟨m',rfl,hs⟩
        exact (MaskAdapter.check_on_valid_mesh (K:=K) m mask
          (parseMesh_valid bits m hm)).mpr hs

theorem count_positive_iff_tree_geometric (bits : Word) :
    0<count bits ↔ ∃m : MaskAdapter.Mesh, parseMesh bits=some m ∧
      ∃mask : Word, mask.length=m.edges.length ∧ mask.count true+1=m.faces.length ∧
        MaskAdapter.MaskConnected m mask ∧ MaskAdapter.Geometric (K:=K) m mask := by
  rw [count_positive_iff]
  constructor
  · rintro ⟨mask,hm⟩
    obtain ⟨m,hparse,hs⟩ := (accepts_iff_tree_geometric (K:=K) bits mask).mp hm
    exact ⟨m,hparse,mask,hs⟩
  · rintro ⟨m,hparse,mask,hs⟩
    exact ⟨mask,(accepts_iff_tree_geometric (K:=K) bits mask).mpr ⟨m,hparse,hs⟩⟩

end ConvexUnfolding.BinaryTarget

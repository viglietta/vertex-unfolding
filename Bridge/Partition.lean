import Bridge.Regions
import Bridge.FaceCount
import Bridge.Static
import Bridge.Census

namespace Bridge
open ConvexUnfolding ConvexUnfolding.MaskAdapter Regions SingleCut

structure Block where
  faces : List Nat
  edges : List Nat

namespace Block
def size (h : List Bool) (r : Block) := (live h r.edges).length
def Inside (M : Mesh) (r : Block) := ∀ i ∈ r.edges, first M i ∈ r.faces ∧ second M i ∈ r.faces
def Joined (M : Mesh) (h : List Bool) (r : Block) := Connected M r.faces (live h r.edges)

theorem sub {r : Block} {rs : List Block} (hr : r ∈ rs) :
    r.edges.Sublist (rs.flatMap Block.edges) := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hr with rfl | tail
    · exact List.sublist_append_left _ _
    · exact (ih tail).trans (List.sublist_append_right _ _)

theorem sum (h : List Bool) (rs : List Block) :
    (live h (rs.flatMap Block.edges)).length = (rs.map (size h)).sum := by
  induction rs with
  | nil => simp [live]
  | cons r rs ih =>
    unfold live at *
    simp only [List.flatMap_cons,List.filter_append,List.length_append,List.map_cons,List.sum_cons,ih]
    rfl

end Block

structure Frame (M : Mesh) where
  flags : List Bool
  patch : Block
  index : Hinge.Full (Bridge.Column.build flags).faces patch.faces (first M) (second M) patch.edges
  numbered : patch.faces.Nodup
  boundary : M.faces.length = patch.faces.length + 1797
  other : List Nat
  guards : List Block
  bases : List Block
  other_count : other.length = 36
  guard_count : guards.length = 13
  base_count : bases.length = 3
  guard_rows : ∀ r ∈ guards, r.faces.length = 137 ∧ r.Inside M
  base_rows : ∀ r ∈ bases, r.faces.length = 3 ∧ r.Inside M
  partition : (patch.edges ++ other ++ guards.flatMap Block.edges ++ bases.flatMap Block.edges).Perm
    (List.range M.edges.length)

private theorem load_count (h : List Bool) :
    (live h (List.range h.length)).length = h.count true := by
  have fill : (List.range h.length).map (fun i => h.getD i false) = h := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rw [List.count_eq_length_filter]
  conv => rhs; arg 1; arg 2; rw [← fill]
  rw [List.filter_map,List.length_map]
  simp [Function.comp_def,live]

namespace Frame
variable {M : Mesh} (F : Frame M)

def N := 1 + F.flags.length + F.flags.count true

theorem patch_size : F.patch.faces.length = 2*F.N+1 :=
  Bridge.Column.numbered_count F.flags _ F.index.num F.numbered F.index.inj F.index.cover

theorem face_count : M.faces.length = 1798 + 2*F.N := by
  rw [F.boundary, F.patch_size]
  omega

def allEdges := F.patch.edges ++ F.other ++ F.guards.flatMap Block.edges ++ F.bases.flatMap Block.edges

theorem patch_sub : F.patch.edges.Sublist F.allEdges :=
  ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans
    (List.sublist_append_left _ _)

theorem guard_sub {r : Block} (hr : r ∈ F.guards) : r.edges.Sublist F.allEdges :=
  ((Block.sub hr).trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)

theorem base_sub {r : Block} (hr : r ∈ F.bases) : r.edges.Sublist F.allEdges :=
  (Block.sub hr).trans (List.sublist_append_right _ _)

theorem label {i} (hi : i ∈ F.allEdges) : i < M.edges.length :=
  List.mem_range.mp (F.partition.subset hi)

theorem count (h : List Bool) (len : h.length = M.edges.length) :
    h.count true = F.patch.size h + (live h F.other).length +
      (F.guards.map (Block.size h)).sum + (F.bases.map (Block.size h)).sum := by
  have eq : (live h F.allEdges).length = (live h (List.range M.edges.length)).length :=
    (F.partition.filter (fun i => h.getD i false)).length_eq
  rw [← load_count, len, ← eq, ← Block.sum, ← Block.sum]
  simp only [allEdges,Block.size,live,List.filter_append,List.length_append]

theorem region {r : Block} {h : List Bool} (ok : check M h = true)
    (sub : r.edges.Sublist F.allEdges) (inside : r.Inside M) :
    ∃ rank child parent, Ranked M r.faces (live h r.edges) rank child parent :=
  from_mask ok ((sub.nodup (F.partition.symm.nodup List.nodup_range)))
    (fun _ hi => F.label (sub.subset hi)) inside

def Broken (h : List Bool) : Prop := ∀ r ∈ F.guards, ¬ r.Joined M h

theorem force {bits : Complexity.Word} {m : Nat} {a : Masks.Mask m}
    (parsed : BinaryTarget.parseMesh bits = some M) (ok : valid .weak bits a = true)
    (bad : F.Broken (hinges a)) :
    F.patch.size (hinges a) = 2*F.N ∧
    (∀ e ∈ F.other, (hinges a).getD e false = true) ∧
    (∀ r ∈ F.guards, r.size (hinges a) = 135) ∧
    (∀ r ∈ F.bases, r.size (hinges a) = 2) := by
  have mesh : check M (hinges a) = true := by
    simpa [valid,BinaryTarget.accepts,parsed] using ok
  have len := ((check_correct (K := Rat) _ _).mp mesh).2.1.1
  obtain ⟨_,_,_,r⟩ := F.region (r := F.patch) mesh F.patch_sub F.index.inside
  have pc : F.patch.size (hinges a) ≤ 2*F.N := by
    have sz := F.patch_size
    have := r.capacity (by omega)
    unfold Block.size
    omega
  have gc : ∀ n ∈ F.guards.map (Block.size (hinges a)), n ≤ 135 := by
    intro n hn
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hn
    obtain ⟨l,inside⟩ := F.guard_rows g hg
    obtain ⟨_,_,_,q⟩ := F.region mesh (F.guard_sub hg) inside
    have := q.disconnected (bad g hg)
    unfold Block.size
    omega
  have bc : ∀ n ∈ F.bases.map (Block.size (hinges a)), n ≤ 2 := by
    intro n hn
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hn
    obtain ⟨l,inside⟩ := F.base_rows g hg
    obtain ⟨_,_,_,q⟩ := F.region mesh (F.base_sub hg) inside
    have := q.capacity (by omega)
    unfold Block.size
    omega
  have ext : (live (hinges a) F.other).length ≤ 36 :=
    F.other_count ▸ List.length_filter_le _ F.other
  obtain ⟨p,s,g,b⟩ := Census.saturated ok parsed _ _ _ _ _ F.face_count (F.count _ len)
    (by rw [List.length_map,F.guard_count]) (by rw [List.length_map,F.base_count])
    pc ext gc bc
  have all : live (hinges a) F.other = F.other :=
    List.filter_sublist.eq_of_length (s.trans F.other_count.symm)
  exact ⟨p,List.filter_eq_self.mp all,fun u hu => g _ (List.mem_map.mpr ⟨u,hu,rfl⟩),
    fun u hu => b _ (List.mem_map.mpr ⟨u,hu,rfl⟩)⟩

end Frame
end Bridge

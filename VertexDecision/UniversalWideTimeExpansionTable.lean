import VertexDecision.UniversalWideTimeExpansionTime

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)
open Decor (Weld Sound)
open Decor.Time (BaseData Job Request)
open Printer
open VertexDecision.Universal.Lattice.Time.SourceTable (scale pos scaleT)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false



open DiskSection
open VertexMachine.Board (Small)
variable {A B : Type} {w : A → Word} {v : B → Word}

theorem representation {F N : Type} [Fintype F] [Fintype N] [DecidableEq N]
    (fs : List F) (vs : List N) (x : N → ETR.Point) (row : F → List N)
    {adj : N → N → Prop} {uses : F → N → Prop}
    (fAll : ∀ i, i ∈ fs) (vAll : ∀ i, i ∈ vs)
    (fd : fs.Nodup) (vd : vs.Nodup) (r : ∀ i, (row i).Nodup)
    (atRow : ∀ i j, j ∈ row i ↔ uses i j)
    (a : PolyhedralSphere (FaceOn (ETR.spatial ∘ x) uses) (ETR.spatial ∘ x) uses adj) :
    (Table.write fs vs x row).Represents ⟨N,F,inferInstance,inferInstance,x,uses,adj⟩ := by
  let f : Scan.Listing F := ⟨fs,fAll⟩
  let v : Scan.Listing N := ⟨vs,vAll⟩
  have valid : (Instance.mk _ _ inferInstance inferInstance x uses adj).valid := a
  have b : 0 < Fintype.card F := Fintype.card_pos_iff.mpr valid.face
  have d : 0 < Fintype.card N := lt_of_lt_of_le (by decide : 0 < 4) a.size
  have ef : f.unique = fs := List.dedup_eq_self.mpr fd
  have ev : v.unique = vs := List.dedup_eq_self.mpr vd
  have out := Table.indexed x row f v b d
  rw [ef,ev] at out
  have fl : (Table.write fs vs x row).rows.length = Fintype.card F :=
    (List.length_map _).trans ((congrArg List.length ef.symm).trans f.length)
  have vl : (Table.write fs vs x row).coordinates.length = Fintype.card N :=
    (List.length_map _).trans ((congrArg List.length ev.symm).trans v.length)
  unfold Table.Represents
  rw [fl,vl]
  refine ⟨_,out,⟨⟨f.names.symm,v.names.symm,fun _ => rfl,?_,?_⟩⟩⟩
  · intro i j
    change j ∈ (row (f.names.symm i)).map v.names ↔ uses (f.names.symm i) (v.names.symm j)
    rw [List.mem_map,← atRow]
    exact ⟨by rintro ⟨z,m,rfl⟩; simpa using m,fun h => ⟨_,h,v.names.apply_symm_apply _⟩⟩
  · intro i
    have eq : uses (f.names.symm i) = fun v => v ∈ row (f.names.symm i) :=
      funext fun j => propext (atRow _ j).symm
    change ((row (f.names.symm i)).map v.names).length = Flags.mass (uses (f.names.symm i))
    rw [eq]
    exact (List.length_map v.names).trans (Table.row_length _ (r _))

variable {V F D : Type} [Fintype V] [Fintype F] [Fintype D] {e : Expansion V F D}

def common (e : Expansion V F D) := Dilation.common (Alg.encode (coord e))

def integer (e : Expansion V F D) := Alg.outputInt (coord e) (vertices e)

omit [Fintype F] in
theorem cleared (a : Full e) :
    0 < (common e : ℝ) ∧
      ETR.spatial ∘ integer e = Dilation.mul (common e : ℝ) (Alg.embed ∘ coord e) := by
  have p := Dilation.positive (Alg.encode (coord e))
  refine ⟨by exact_mod_cast p,?_⟩
  have nd : (vertices e).Nodup := extend_unique _ a.simple a.unique
  rw [integer,Alg.outputInt_eq _ nd (vertices_all a),
    Dilation.cleared,Alg.encode_real]
  rfl

theorem written [DecidableEq V] [DecidableEq D] {uses : AddedF F D → AddedV V D → Prop}
    {adj : AddedV V D → AddedV V D → Prop} (a : Full e)
    (rows : ∀ i j, j ∈ cornerList e i ↔ uses i j)
    (ok : PolyhedralSphere (FaceOn (ETR.spatial ∘ integer e) uses)
      (ETR.spatial ∘ integer e) uses adj) :
    (extension e).Represents ⟨_,_,inferInstance,inferInstance,integer e,uses,adj⟩ :=
  representation _ _ _ _ (facets_all a) (vertices_all a)
    (extend_unique _ a.once a.unique) (extend_unique _ a.simple a.unique) (noRepeats a) rows ok


end VertexDecision.Universal.WideTime

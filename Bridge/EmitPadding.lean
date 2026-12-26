import Bridge.EmitSlots
import Bridge.SequenceNumbers

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionI.Reg3 (blockOf blockOf_spec blockOf_polyTime powTwoW powTwoW_eq powTwoW_polyTime value_pw)
variable {n : Nat}

theorem trim_size (w : Word) (h : value w ≠ 0) :
    (trim w).length = (value w).log2 + 1 := by
  have le := trim_length_of_value_lt w ((value w).log2 + 1)
    ((Nat.log2_lt h).mp (Nat.lt_succ_self _))
  have lt := value_lt_pow_length (trim w)
  rw [trim_value] at lt
  have := (Nat.log2_lt h).mpr lt
  omega

def nLabels (z : Word) := size (labels z)
def nSlots (z : Word) := size (slots z)
def nGroups (z : Word) := nLabels z ++ nSlots z
def withEnds (z : Word) := [true,true] ++ (nLabels z ++ nLabels z ++ nGroups z)
def initialSize (z : Word) := withEnds z ++ (nGroups z ++ [true])

def longer (u v : Word) := u ++ v.drop u.length

theorem longer_size (u v : Word) : (longer u v).length = max u.length v.length := by
  rw [longer,List.length_append,List.length_drop]
  omega

theorem longer_poly {f g : Word → Word} (pf : PolyTime f) (pg : PolyTime g) :
    PolyTime (fun z => longer (f z) (g z)) := cat_poly pf (drop_poly pg pf)

def depth (z : Word) := longer (ones 540) (longer (trim (width z)) (initialSize z))
def scale (z : Word) := powTwoW (depth z)
def nTotal (z : Word) := depth z ++ depth z ++ depth z
def nPads (z : Word) := (nTotal z).drop (withEnds z).length
def surplus (z : Word) := (nPads z).drop (nGroups z).length
def trailing (z : Word) := nSlots z ++ nSlots z ++ surplus z ++ [false]
def flags (z : Word) := blockOf [false,false,true] nLabels z ++
  List.replicate (trailing z).length false

theorem nLabels_poly : PolyTime nLabels :=
  polyTime_comp (g:=size) (f:=labels) size_poly labels_poly
theorem nSlots_poly : PolyTime nSlots :=
  polyTime_comp (g:=size) (f:=slots) size_poly slots_poly
theorem nGroups_poly : PolyTime nGroups := cat_poly nLabels_poly nSlots_poly
theorem withEnds_poly : PolyTime withEnds :=
  cat_poly (const_poly _) (cat_poly (cat_poly nLabels_poly nLabels_poly) nGroups_poly)
theorem initialSize_poly : PolyTime initialSize :=
  cat_poly withEnds_poly (cat_poly nGroups_poly (const_poly _))
theorem depth_poly : PolyTime depth :=
  longer_poly (const_poly _) (longer_poly
    (polyTime_comp (g:=trim) trim_polyTime width_poly) initialSize_poly)
theorem scale_poly : PolyTime scale :=
  polyTime_comp (g:=powTwoW) (f:=depth) powTwoW_polyTime depth_poly
theorem nTotal_poly : PolyTime nTotal := cat_poly (cat_poly depth_poly depth_poly) depth_poly
theorem nPads_poly : PolyTime nPads := drop_poly nTotal_poly withEnds_poly
theorem surplus_poly : PolyTime surplus := drop_poly nPads_poly nGroups_poly
theorem trailing_poly : PolyTime trailing :=
  cat_poly (cat_poly (cat_poly nSlots_poly nSlots_poly) surplus_poly) (const_poly _)
theorem flags_poly : PolyTime flags :=
  cat_poly (blockOf_polyTime _ _ nLabels_poly) (repeat_poly false trailing_poly)

variable (I : Instance n)

theorem nLabels_spec : (nLabels (NCLWord.encode I)).length = I.problem.labels.length := by
  rw [nLabels,labels_spec,row,size_spec,ones_length,List.length_map]
theorem nSlots_spec : (nSlots (NCLWord.encode I)).length = (Slots.items I.problem.cnf).length := by
  rw [nSlots,slots_spec,size_spec,ones_length,List.length_map]
theorem nGroups_spec : (nGroups (NCLWord.encode I)).length = Padded.groupCount I.problem := by
  rw [nGroups,List.length_append,nLabels_spec,nSlots_spec]
  rfl
theorem withEnds_spec : (withEnds (NCLWord.encode I)).length = 2 + Padded.items I.problem := by
  simp only [withEnds,List.length_append,List.length_cons,List.length_nil,nLabels_spec,nGroups_spec,
    Padded.items,Padded.groupCount]
  omega
theorem initialSize_spec :
    (initialSize (NCLWord.encode I)).length = Padded.n0 I.problem := by
  rw [initialSize,List.length_append,List.length_append,withEnds_spec,nGroups_spec]
  rfl
theorem depth_spec :
    (depth (NCLWord.encode I)).length = Dimension.D I.problem.B (Padded.n0 I.problem) := by
  have h : value (width (NCLWord.encode I)) ≠ 0 := by
    rw [width_spec]
    have := I.problem.room
    omega
  rw [depth,longer_size,longer_size,ones_length,trim_size _ h,
    width_spec,initialSize_spec,Dimension.D_eq]
theorem scale_spec : value (scale (NCLWord.encode I)) = Padded.σ I.problem := by
  rw [scale,powTwoW_eq,value_pw,depth_spec]
  rfl
theorem nTotal_spec : (nTotal (NCLWord.encode I)).length = Padded.count I.problem := by
  rw [nTotal,List.length_append,List.length_append,depth_spec,Padded.count,Dimension.N]
  omega
theorem nPads_spec : (nPads (NCLWord.encode I)).length = Padded.s I.problem := by
  rw [nPads,List.length_drop,nTotal_spec,withEnds_spec]
  rfl
theorem surplus_spec :
    (surplus (NCLWord.encode I)).length = Padded.s I.problem - Padded.groupCount I.problem := by
  rw [surplus,List.length_drop,nPads_spec,nGroups_spec]
theorem trailing_spec : (trailing (NCLWord.encode I)).length =
    2 * (Slots.items I.problem.cnf).length + (Padded.s I.problem - Padded.groupCount I.problem) + 1 := by
  simp only [trailing,List.length_append,nSlots_spec,surplus_spec,List.length_cons,List.length_nil,
    Nat.two_mul]
theorem flags_spec : flags (NCLWord.encode I) = Sequence.flags I.problem := by
  rw [flags,blockOf_spec,nLabels_spec,trailing_spec]
  rfl

end Bridge.Emit

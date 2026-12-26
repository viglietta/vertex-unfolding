import VertexDecision.UniversalLatticeStations
import VertexDecision.UniversalParts

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun

namespace VertexDecision.Universal.Lattice.Time
open Trace Trace.Build
open VertexMachine.Board (Small)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u a b : A → ℤ}
  {i j : A → ℕ} {x y : A → XY}

open VertexDecision.Array (Equation)
open VertexMachine.Board (tapCode)
open scoped Classical
set_option synthInstance.maxSize 16384

section
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)}

theorem taps_unique (Q : Fin m → Equation (Fin n)) : (taps Q).data.Nodup := by
  have e : (addresses (n+3*m)).data.Nodup :=
    (List.nodup_finRange 6).product ((List.nodup_finRange (n+3*m+1)).product
      ((List.nodup_finRange (n+3*m+1)).product
        ((List.nodup_finRange 8).product (show [false,true].Nodup by decide))))
  have source (a : Tap.Address (n+3*m)) (p : Tap Q)
      (hp : p ∈ readTap Q (readPort a)) : a = p.addr := by
    change readTap Q (readPort a) = some p at hp
    unfold readTap at hp
    split at hp
    · split at hp
      · contradiction
      · cases hp
        obtain ⟨f,i,j,k,b⟩ := a
        fin_cases f <;> rfl
    contradiction
  exact e.filterMap (f:=fun a => readTap Q (readPort a))
    fun a b p s t => (source a p s).trans (source b p t).symm

theorem jobs_perm (Q : Fin m → Equation (Fin n)) :
    ((taps Q).data.filter Tap.left).Perm ((jobs Q).map Subtype.val) := by
  apply (List.perm_ext_iff_of_nodup ((taps_unique Q).filter _)
    ((show (jobs Q).Nodup from Finset.nodup_toList _).map Subtype.val_injective)).mpr
  intro p
  rw [List.mem_filter,List.mem_map]
  refine ⟨fun h => ⟨⟨p,h.2⟩,jobs_all _,rfl⟩,?_⟩
  rintro ⟨a,_,rfl⟩
  exact ⟨(taps Q).all _,a.property⟩

def record (u : ℤ) (hu : 0 < u) (p : Address Q) :=
  pairWords (tapCode p.val) (encode (blockAt u hu p))

theorem table_perm (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    (table u hu Q).Perm ((jobs Q).map (record u hu)) := by
  have h := (jobs_perm Q).map (entry u hu)
  rw [List.map_map] at h
  exact h

end

structure Batch where
  bits : Word
  denominator : ℤ
  positive : 0 < denominator

namespace Batch

def input (b : Batch) := pairWords b.bits (Binary.integer b.denominator)
def equations (b : Batch) := (Reduction.generate (Binary.parse b.bits).2).equations
def output (b : Batch) := table b.denominator b.positive b.equations

theorem batchT : Fast input (fun b => encodeList b.output) := by
  have h := Fast.self input
  have z : Zval input denominator := readZ (VertexMachine.whole (right h))
  exact listT (Q:=equations) positive z
    (Rows.via (VertexMachine.Board.tapList Source.generateT) bits (left h))

theorem machine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ b : Batch, x = b.input → ∃ rows, tape.output = encodeList rows ∧
        rows.Perm ((jobs b.equations).map (record b.denominator b.positive)) := by
  obtain ⟨M,c,k,h⟩ := singleTape batchT
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,r,q⟩ := h x
  exact ⟨t,y,v,r,fun b e => ⟨b.output,q b e,table_perm _ _ _⟩⟩

end Batch

namespace SourceTable

def grid (s : Word) := Reduction.generate (Binary.parse s).2
def scale (s : Word) : ℤ := 10^9 + (grid s).side

theorem big (s : Word) : 10^9 ≤ scale s := by unfold scale; omega
theorem fits (s : Word) : ((grid s).side : ℤ) ≤ scale s := by unfold scale; omega
theorem pos (s : Word) : 0 < scale s := positive (big s)

theorem scaleT : Zval id scale :=
  plus (fixed (10^9)) (fromNat (Param.castQ (VertexMachine.Board.dim Source.generateT)))

def output (s : Word) := pairWords (Binary.integer (scale s))
  (encodeList (table (scale s) (pos s) (grid s).equations))

theorem emit : Fast id output := (emitInt scaleT).pair (tableT pos scaleT Source.generateT)

theorem machine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∃ rows, tape.output = pairWords (Binary.integer (scale x)) (encodeList rows) ∧
        rows.Perm ((jobs (grid x).equations).map (record (scale x) (pos x))) := by
  obtain ⟨M,c,k,h⟩ := singleTape emit
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,r,q⟩ := h x
  exact ⟨t,y,v,r,_,q x rfl,table_perm _ _ _⟩

end SourceTable

end
end VertexDecision.Universal.Lattice.Time

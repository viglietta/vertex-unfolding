import VertexDecision.UniversalRunSound

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Universal

namespace VertexMachine.UniversalRun
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word}

open VertexDecision.Tilt VertexDecision.Ten VertexDecision.Universal.Stock
open Param (constant negQ)
variable {L : A → ℚ} {m i : A → ℕ}

open VertexDecision.Trace.Build
open RealSystem

namespace Data

def jobs (a : Data) (L : ℚ) :=
  pairWords (Binary.number a.height) (encodeList (a.D.welds.map fun e =>
    pairWords (weldCode e) (printKit L a.height)))

theorem jobsT {a : A → Data} (h : Fast w fun x => (a x).code) (q : Qval w L) :
    Fast w fun x => (a x).jobs (L x) := by
  have m := heightT.via a h
  have p := printKitT q m
  exact (emitNat m).pair (Rows.transform (Rows.via weldsT a h)
    (d:=fun x e => pairWords (weldCode e) (printKit (L x) (a x).height))
    fun j _ v s => s.pair (p.via j v))

theorem physical_machine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ a : Data, ∀ L : ℚ, x = pairWords a.code (ratWord L) → tape.output = a.jobs L := by
  have h : Fast input (fun y => y.1.jobs y.2) :=
    jobsT (a:=Prod.fst) (L:=Prod.snd) (left (Fast.self input)) (right (Fast.self input))
  obtain ⟨M,c,k,s⟩ := singleTape h
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,r,q⟩ := s x
  exact ⟨t,y,v,r,fun a L => q (a,L)⟩

def linked (a : Data) (L : ℚ) (M : Fin a.n → Motion) :=
  a.D.layout M ∧ ∀ w ∈ a.D.welds, ∃ X : Piece a.height → World.Pose,
    positions L a.height X ∧ World.matrix (X (.inl false)) = array (M w.1) ∧
      World.matrix (X (.inl true)) = array (M w.2)

theorem size (m : ℕ) : Fintype.card (Piece m) = 2*m+8 := by
  simp [Piece,Arm,Fintype.card_sum,Fintype.card_prod]
  omega

theorem boundaries (L : ℚ) (m : ℕ) (p : Piece m) : (boundary L m p).length ≤ 10 := by
  rcases p with (_|_)|⟨j,i⟩
  · simp [boundary]
  · simp [boundary,receiver]
  simpa [boundary,vertices] using (vertex_bound L (.inr (j,i) : Piece m)).2

theorem guarantee (L : ℚ) (m : ℕ) (big : 40000 ≤ L) (X : Piece m → World.Pose)
    (s : positions L m X) :
    ∀ i j, 9 * |World.matrix (X (.inl true)) i j - World.matrix (X (.inl false)) i j| <
      Distance.accuracy (m+3) := (coupling big s).close

theorem snaps (a : Data) (L : ℚ) (big : 40000 ≤ L) (root : Fin a.n)
    (conn : ∀ i, Relation.ReflTransGen a.D.adj root i)
    (h : ∃ M, a.linked L M) : ∃ N, a.D.rigid N := by
  obtain ⟨M,u,w⟩ := h
  exact snap a big conn u w

structure Guarantee (L : ℚ) (m : ℕ) : Prop where
  connected : (graph m).Tree
  count : Fintype.card (Piece m) = 2*m + 8
  short : ∀ p, (boundary L m p).length ≤ 10
  tight : ∀ X, positions L m X →
    ∀ i j, 9 * |World.matrix (X (.inl true)) i j - World.matrix (X (.inl false)) i j| <
      Distance.accuracy (m+3)

theorem all_sizes (L : ℚ) (big : 40000 ≤ L) (m : ℕ) : Guarantee L m :=
  ⟨tree m,size m,boundaries L m,guarantee L m big⟩

theorem certified (L : ℚ) (big : 40000 ≤ L) :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ a : Data, x = a.code →
        tape.output = a.jobs L ∧ a.height = a.D.limit a.width a.width ∧
        Guarantee L a.height ∧
        (∀ root, (∀ i, Relation.ReflTransGen a.D.adj root i) →
          (∃ M, a.linked L M) → ∃ N, a.D.rigid N) := by
  obtain ⟨M,c,k,h⟩ := singleTape (jobsT (a:=id) (Fast.self code) (constant L))
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,r,q⟩ := h x
  exact ⟨t,y,v,r,fun a e => ⟨q a e,a.exactHeight,all_sizes L big a.height,snaps a L big⟩⟩

end Data

end
end VertexMachine.UniversalRun


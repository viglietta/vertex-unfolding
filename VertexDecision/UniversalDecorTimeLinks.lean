import VertexDecision.UniversalDecorTimeNames

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Decor.Time
open Cap
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word}
  {q : A → Job} {m : A → ℕ}
  {p : ∀ x, Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
  {b : ∀ x, Branch (q x).a.D (q x).d}
  {e : ∀ x, (q x).Strut} {f : ∀ x, (q x).Post}

theorem srcT (h : Fast w fun x => (q x).input) (u : Ix w p) :
    Ix w fun x => ((q x).a.D.pins.get (p x)).src :=
  boundedT (sizeT h) (left (Rows.pick (pinsT h) p u))

theorem dstT (h : Fast w fun x => (q x).input) (u : Ix w p) :
    Ix w fun x => ((q x).a.D.pins.get (p x)).dst :=
  boundedT (sizeT h) (left (right (Rows.pick (pinsT h) p u)))

theorem donorT (h : Fast w fun x => (q x).input) (u : Ix w z) :
    Ix w fun x => main (q x).flip (z x) false := by
  have s := Rows.pick (weldsT h) z u
  refine boundedT (sizeT h) (((flipT h u).branch (right s) (left s)).change fun x => ?_)
  cases g : (q x).flip (z x) <;> simp [main,g]

theorem nextT (h : Fast w fun x => (q x).input)
    (u : Fast w fun x => (q x).branchName (b x)) :
    Fast w fun x => (q x).postName ((q x).links.right (.inr (b x))) := by
  have a : Ix w (fun x => (b x).1) := left u
  have j : Bit w fun x => (b x).2.1 := left (right u)
  have i : Ix w fun x => (b x).2.2 := right (right u)
  have k := i.add (Len.const 1)
  have zero := (Fast.const [false]).cat (donorT h a)
  have succ := (Fast.const [true]).cat (a.pair (j.pair k))
  refine ((eqNat k ((heightT h).add (Len.const 3))).branch zero succ).change fun x => ?_
  change _ = (q x).postName (copy (q x).flip (b x).1
    (Stock.node (q x).d (b x).2.1 ((b x).2.2.val+1)))
  simp only [Stock.node,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem leftT (h : Fast w fun x => (q x).input)
    (u : Fast w fun x => (q x).strutName (e x)) :
    Fast w fun x => (q x).postName ((q x).links.left (e x)) := by
  apply bySum (i:=e) (c:=fun _ => VertexMachine.key) (d:=fun x => (q x).branchName)
    (f:=fun x a => (q x).postName ((q x).links.left a)) u
  · intro B v j i s t
    exact (Fast.const [false]).cat (srcT (h.via j s) (p:=i) t)
  intro B v j i s t
  exact (Fast.const [true]).cat t

theorem rightT (h : Fast w fun x => (q x).input)
    (u : Fast w fun x => (q x).strutName (e x)) :
    Fast w fun x => (q x).postName ((q x).links.right (e x)) := by
  apply bySum (i:=e) (c:=fun _ => VertexMachine.key) (d:=fun x => (q x).branchName)
    (f:=fun x a => (q x).postName ((q x).links.right a)) u
  · intro B v j i s t
    exact (Fast.const [false]).cat (dstT (h.via j s) (p:=i) t)
  intro B v j i s t
  exact nextT (h.via j s) (b:=i) t

end VertexDecision.Universal.Decor.Time

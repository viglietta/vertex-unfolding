import VertexDecision.UniversalDecorTimeInput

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

namespace Job

def branchList (q : Job) : Listing (Branch q.a.D q.d) :=
  (Listing.fin q.a.D.welds.length).prod (Listing.bool.prod (Listing.fin (q.d+3)))

def postList (q : Job) : Listing q.Post := (Listing.fin q.a.n).sum q.branchList
def strutList (q : Job) : Listing q.Strut := (Listing.fin q.a.D.pins.length).sum q.branchList

def branchName (q : Job) : Branch q.a.D q.d → Word :=
  prod VertexMachine.key (prod (fun b => [b]) VertexMachine.key)

def postName (q : Job) : q.Post → Word := sum VertexMachine.key q.branchName
def strutName (q : Job) : q.Strut → Word := sum VertexMachine.key q.branchName

def postIndex (q : Job) : q.Post ≃ Fin (Fintype.card q.Post) := q.postList.names
def strutIndex (q : Job) : q.Strut ≃ Fin (Fintype.card q.Strut) := q.strutList.names

theorem branch_inj (q : Job) : Function.Injective q.branchName :=
  prod_inj key_inj (prod_inj bool_inj key_inj)

theorem post_inj (q : Job) : Function.Injective q.postName :=
  sum_inj key_inj q.branch_inj

theorem strut_inj (q : Job) : Function.Injective q.strutName :=
  sum_inj key_inj q.branch_inj

end Job

theorem branchesT (h : Fast w fun x => (q x).input) :
    Given w (fun x => (q x).branchList) (fun x => (q x).branchName) :=
  Given.pair (VertexMachine.Board.finite (Rows.size (weldsT h)))
    (Given.pair (l:=fun _ => Listing.bool) (c:=fun _ b => [b])
      (Fast.const _) (VertexMachine.Board.finite ((heightT h).add (Len.const 3))))

theorem postsT (h : Fast w fun x => (q x).input) :
    Param.Names w (fun x => (q x).postName) (fun x => (q x).postIndex) :=
  Param.named (Given.alt (VertexMachine.Board.finite (sizeT h)) (branchesT h))
    (fun _ => Job.post_inj _)

theorem strutsT (h : Fast w fun x => (q x).input) :
    Param.Names w (fun x => (q x).strutName) (fun x => (q x).strutIndex) :=
  Param.named (Given.alt (VertexMachine.Board.finite (Rows.size (pinsT h))) (branchesT h))
    (fun _ => Job.strut_inj _)

end VertexDecision.Universal.Decor.Time

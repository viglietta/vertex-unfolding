import VertexDecision.UniversalDecorTimeGraph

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

theorem leftMap (h : Fast w fun x => (q x).input) :
    Param.Maps w (fun x => (q x).strutName) (fun x => (q x).postName)
      (fun x => (q x).links.left) :=
  ⟨fun j i s t => leftT (h.via j s) (e:=i) t⟩

theorem rightMap (h : Fast w fun x => (q x).input) :
    Param.Maps w (fun x => (q x).strutName) (fun x => (q x).postName)
      (fun x => (q x).links.right) :=
  ⟨fun j i s t => rightT (h.via j s) (e:=i) t⟩

def Job.net (q : Job) (s : q.Strut) : DiskSection.Alg.Network q.Post q.Strut where
  nodes := order q.postIndex
  edges := order q.strutIndex
  G := q.links
  s := s

theorem networkT (h : Fast w fun x => (q x).input)
    (u : Fast w fun x => (q x).strutName (e x)) :
    Print.Net w (fun x => (q x).net (e x)) (fun x => (q x).postName)
      (fun x => (q x).strutName) :=
  ⟨fun _ => Job.post_inj _,fun _ => Job.strut_inj _,(postsT h).rows,(strutsT h).rows,u,
    (leftMap h).call,(rightMap h).call⟩

theorem firstNetT (h : Fast w fun x => (q x).input)
    (p : ∀ x, 0 < (q x).a.D.pins.length) :
    Print.Net w (fun x => (q x).net (.inl ⟨0,p x⟩)) (fun x => (q x).postName)
      (fun x => (q x).strutName) := networkT h (e:=fun x => .inl ⟨0,p x⟩) (Fast.const [false])

theorem machine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ q : Job, x = q.input → tape.output = q.output ∧
        (∀ i, q.numbered.left (q.strutIndex i) = q.postIndex ((graph q.d q.flip).left i) ∧
          q.numbered.right (q.strutIndex i) = q.postIndex ((graph q.d q.flip).right i)) ∧
        Fintype.card q.Post = q.a.n + q.a.D.welds.length * (2*q.d+6) ∧
        Fintype.card q.Strut = q.a.D.pins.length + q.a.D.welds.length * (2*q.d+6) ∧
        (∀ _ : Fin q.a.n, Sound q.a.D → q.a.D.graph.Tree → q.numbered.Tree) := by
  obtain ⟨M,c,k,r⟩ := singleTape (outputT (q:=id) (Fast.self Job.input))
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,s,g⟩ := r x
  refine ⟨t,y,v,s,fun q h => ⟨g q h,q.exact,?_,count_edges _ _,?_⟩⟩
  · simpa only [Fintype.card_fin] using count_faces q.a.D q.d
  exact fun i a t => q.tree (.inl i) (tree i a t q.d q.flip)

end VertexDecision.Universal.Decor.Time

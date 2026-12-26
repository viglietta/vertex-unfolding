import VertexDecision.UniversalStampSource

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Stamp
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)

set_option maxHeartbeats 170000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Decor (Weld Sound)
open Decor.Time (Job BaseData Request)
variable {A B : Type} {w : A → Word} {v : B → Word}
    {q : A → Job} {L : A → ℚ} {r : ∀ x, BaseData (q x)}
    {i : ∀ x, Fin (q x).a.n} {p : ∀ x, Decor.Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
    {flag sense : ∀ x, Fin (q x).a.n → Bool}
    {a : ∀ x, Sound (q x).a.D}

structure Controls where
  job : Job
  sound : Sound job.a.D
  tree : job.a.D.graph.Tree
  flag : Fin job.a.n → Bool
  sense : Fin job.a.n → Bool
  span : ℚ

def Controls.input (b : Controls) :=
  pairWords b.job.input (pairWords (items b.flag) (pairWords (items b.sense) (ratWord b.span)))

def Controls.output (b : Controls) := supply b.job b.sound b.flag b.sense b.span

theorem controlsT : Fast Controls.input fun x => x.output.input := by
  have k := Fast.self Controls.input
  exact supplyT (q:=Controls.job) (left k) Controls.sound Controls.tree
    (flag:=Controls.flag) (sense:=Controls.sense) (L:=Controls.span)
    (left (right k)) (left (right (right k))) (right (right (right k)))

theorem machine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ b : Controls, x = b.input → tape.output = b.output.input :=
  singleTape controlsT

def Stamped (q : Job) (flag : Fin q.a.n → Bool) (r : Decor.Rims q.flip)
    (b : BaseData q) : Prop :=
  (∀ i, flag i = true → (b.rim i).length = 10 ∧ (b.rim i).map real2 = r.rim i) ∧
  (∀ p j, flag (oldFace q p j) = true → real2 (b.main p j) = r.port (.inl (p,j))) ∧
    ∀ z j, real2 (b.side z j) = r.side z j

section

variable {q : Job} {u : ℤ} {L : ℚ} {flag : Fin q.a.n → Bool}
  (b : Fabric.Links q.a.D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
  (sense : Fin q.a.n → Bool) (rest : ∀ i, flag i = false → Outline q.a.D u i)
  (a : Sound q.a.D) (t : q.a.D.graph.Tree) (c : Exclusive.Clear q.a.D.pins)
  (run : ∀ w, flag (Decor.main q.flip w false) = true)
  (order : ∀ i h, Ordered (b.part i h))

include order in
theorem stamped (r : BaseData q) :
    Stamped q flag (b.rims hu big sense rest a t c q.flip run) (paint q a flag sense L r) := by
  refine ⟨fun i h => ⟨?_,plate_eq b hu big sense rest a t c run order r i h⟩,
    main_eq b hu big sense rest a t c run order r,weld_eq b hu big sense rest a t c run order r⟩
  simp only [paint,h,ite_true,Stamp.outline,Fabric.size]
end

open VertexDecision.Universal.Lattice.Time.SourceTable (scale)


def block (x : Word) (g : Fin (Printer.supply x).n → Bool) :=
  template x g (blank (job x))

theorem blockT {g : ∀ x, Fin (Printer.supply x).n → Bool} (s : Bits id g) :
    Fast id fun x => (block x (g x)).input := templateT s (blankT jobT)

def StampedAt (x : Data) (flip : Weld x.D → Bool) (flag : Fin x.n → Bool)
    (b : Decor.Rims flip) (r : BaseData (Job.mk x x.height flip)) :=
  Stamped (Job.mk x x.height flip) flag b r

section
variable {d : Data} {f : Weld d.D → Bool} {u : ℤ} {L : ℚ} {flag : Fin d.n → Bool}
  (b : Fabric.Links d.D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
  (sense : Fin d.n → Bool) (rest : ∀ i, flag i = false → Outline d.D u i)
  (a : Sound d.D) (t : d.D.graph.Tree) (c : Exclusive.Clear d.D.pins)
  (run : ∀ w, flag (Decor.main f w false) = true)
  (order : ∀ i h, Ordered (b.part i h))

include order in
theorem stampedSource :
    StampedAt d f flag (b.rims hu big sense rest a t c f run)
      (supply (Job.mk d d.height f) a flag sense L) :=
  stamped (q:=Job.mk d d.height f) b hu big sense rest a t c run order (blank _)
end

theorem block_exact (x : Word) (g : Fin (Printer.supply x).n → Bool)
    (rest : ∀ i, Decor.powered x i = false → Outline (Printer.supply x).D (scale x) i) :
    StampedAt (Printer.supply x) (Decor.select x) (Decor.powered x) (staged x (Printer.ample x) g rest) (block x g) :=
  stampedSource (d:=Printer.supply x) (f:=Decor.select x) (flag:=Decor.powered x) (Fabric.printed x) (Lattice.Time.SourceTable.pos x) (Printer.ample x)
    g rest (Decor.printed x) (Printer.tree x) (Decor.unique_slots x)
    (fun w => (Decor.selected x w).1) (arranged x)

theorem direct (b : Bool) :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (block x (fun _ => b)).input ∧
      ∀ rest, StampedAt (Printer.supply x) (Decor.select x) (Decor.powered x)
        (staged x (Printer.ample x) (fun _ => b) rest) (block x (fun _ => b)) := by
  have h := blockT (g:=fun _ _ => b) (constT (Decor.Time.sizeT jobT) b)
  obtain ⟨M,c,k,r⟩ := singleTape h
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,p,j⟩ := r x
  exact ⟨t,y,v,p,j x rfl,block_exact x (fun _ => b)⟩

end VertexDecision.Universal.Stamp

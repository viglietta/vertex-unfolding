import VertexDecision.UniversalStampFit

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

open Printer (sourceOrder)
open VertexDecision.Universal.Lattice.Time.SourceTable (scale pos)
open scoped Classical

theorem indexed {F : Type} [Fintype F] [DecidableEq F] {D : Board F} {u : ℤ}
    {flag : F → Bool} (b : Fabric.Links D u flag) (p : Printer.PrintOrder D)
    (a : ∀ i h, Ordered (b.part i h)) (j : Fin p.data.n) (h : Decor.rankedRole p flag j = true) :
    Ordered ((b.index p).part j h) := a _ h

theorem arranged (x : Word) (j : Fin (Printer.supply x).n) (h : Decor.powered x j = true) :
    Ordered ((Fabric.printed x).part j h) :=
  indexed (connectors (pos x) _) (sourceOrder x) ordered j h

theorem power_rows {F : Type} [Fintype F] [DecidableEq F] {D : Board F}
    (p : Printer.PrintOrder D) (f : F → Bool) :
    items (Decor.rankedRole p f) = encodeList (p.ids.map fun i => [f i]) := by
  let b := fun i : F => [f i]
  have h : (List.finRange p.ids.length).map p.ids.get = p.ids := by
    apply List.ext_getElem
    · simp
    intro i _ _
    rw [List.getElem_map,List.getElem_finRange]
    rfl
  have g := congrArg (List.map b) h
  rw [List.map_map] at g
  exact congrArg encodeList g

theorem flagsT : Bits id Decor.powered := by
  have g := Rows.transform (Printer.idsT Decor.Time.originalsT)
    (d:=fun _ i => [Decor.active i]) (fun _ i _ h => Decor.Time.activeT (i:=i) h)
  exact g.change fun x => (power_rows (sourceOrder x) Decor.active).symm

abbrev job (x : Word) : Job := ⟨Printer.supply x,(Printer.supply x).height,Decor.select x⟩

theorem jobT : Fast id fun x => (job x).input := Decor.Time.sourceT

def template (x : Word) (sense : Fin (Printer.supply x).n → Bool)
    (r : BaseData (job x)) :=
  paint (job x) (Decor.printed x) (Decor.powered x) sense (Printer.span x) r

theorem templateT {g : ∀ x, Fin (Printer.supply x).n → Bool}
    {r : ∀ x, BaseData (job x)} (s : Bits id g)
    (h : Fast id fun x => (r x).input) :
    Fast id fun x => (template x (g x) (r x)).input :=
  paintT jobT Decor.printed Printer.tree flagsT s Printer.spanT h

def Exact (x : Data) (flip : Weld x.D → Bool) (r : BaseData (Job.mk x x.height flip))
    (b : Decor.Rims flip) (c : Exclusive.Clear x.D.pins) :=
  r.Matches (b.base c)

section
variable {d : Data} {f : Weld d.D → Bool} {u : ℤ} {L : ℚ} {flag : Fin d.n → Bool}
  (b : Fabric.Links d.D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
  (sense : Fin d.n → Bool) (rest : ∀ i, flag i = false → Outline d.D u i)
  (a : Sound d.D) (t : d.D.graph.Tree) (c : Exclusive.Clear d.D.pins)
  (run : ∀ w, flag (Decor.main f w false) = true)
  (order : ∀ i h, Ordered (b.part i h))

include order in
theorem exactAt (r : BaseData (Job.mk d d.height f))
    (e : Complete (Job.mk d d.height f) u flag rest r) :
    Exact d f (paint (Job.mk d d.height f) a flag sense L r)
      (b.rims hu big sense rest a t c f run) c :=
  matched (q:=Job.mk d d.height f) b hu big sense rest a t c run order r e
end

theorem template_eq (x : Word) (sense : Fin (Printer.supply x).n → Bool)
    (rest : ∀ i, Decor.powered x i = false → Outline (Printer.supply x).D (scale x) i)
    (r : BaseData (job x))
    (e : Complete (job x) (scale x) (Decor.powered x) rest r) :
    Exact (Printer.supply x) (Decor.select x) (template x sense r) (Fabric.staged x (L:=Printer.span x)
      (Printer.ample x) sense rest) (Decor.unique_slots x) :=
  exactAt (d:=Printer.supply x) (f:=Decor.select x) (u:=scale x) (L:=Printer.span x) (flag:=Decor.powered x) (Fabric.printed x) (pos x) (Printer.ample x)
    sense rest (Decor.printed x) (Printer.tree x) (Decor.unique_slots x)
    (fun w => (Decor.selected x w).1) (arranged x) r e

end VertexDecision.Universal.Stamp

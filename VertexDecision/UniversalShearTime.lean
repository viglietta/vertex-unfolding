import VertexDecision.UniversalShearDraw
import VertexMachine.Signs

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.Shear
open Cap Cap.Pins Tilt
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}
  {M C : ∀ i, R i → Tilt.P2}

theorem bitsT (t : Len w n) : Len w fun x => bits (n x) :=
  ((Len.const 4).mul t).add (Len.const 3)

theorem boundT (t : Len w n) : Qval w fun x => bound (n x) :=
  powerT (constant 2) (bitsT t)

variable (s : PinsTime w pU pK e a r k) (c : Maps w e (fun _ => xy) M) (t : Len w n)

omit [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] in
theorem panel_list (s : PinsTime w pU pK e a r k) : Print.All w pU := by
  have list : Rows w (fun x => (order (r x)).map (a x).owner) pU :=
    Rows.map s.flags.rows s.own.call
  refine ⟨_,list,fun x i => iff_of_true ?_ (Finset.mem_univ _)⟩
  obtain ⟨y,hy⟩ := (a x).plates.occupied i
  exact List.mem_map.mpr ⟨y,order_all _ _,hy⟩

include s c t in
theorem shiftT {x : ∀ i, R i} (v : Fast w fun i => e i (x i)) :
    Qval w fun i => shift (a i) (M i) (n i) (x i) := by
  have p := xyT (c.get v)
  have z := s.everyFlag.filter (p:=fun i y => (M i (x i)).1 < (M i y).1)
    (fun j y h g => less (p.x.via j h) (xyT (c.call j y h g)).x)
  have b := addQ (addQ (boundT t) (constant 4)) (mulQ (constant 4) (castQ (z.card s.flags.inj)))
  have l := (xyT (c.get (s.back.get v))).x
  have r := (xyT (c.get (s.along.get v))).x
  refine ((less r l).branch b (negQ b)).change fun i => ?_
  simp only [shift,decide_eq_true_eq]
  split <;> rfl

include s c t in
theorem outputT :
    Maps w pU (fun _ => xy) fun i => output (a i) (k i) (M i) (n i) := by
  let j i := pathInfo (a i) (a i).root (order (k i))
  have y : Maps w pU pU (fun i x => (j i x).2.1) :=
    ⟨fun l i h p => left (s.pathT.call l i h p)⟩
  have z : Maps w pU (fun _ => ratWord)
      (fun i x => shift (a i) (M i) (n i) (j i x).2.2.2) :=
    ⟨fun l i h p => shiftT (s.via l h) (c.via l h) (t.via l h)
      (right (right (s.pathT.call l i h p)))⟩
  have val := addQ (addQ (boundT t) (constant 5)) (mulQ (constant 4) (castQ s.flags.count))
  constructor
  intro B u l i h p
  have a := bandsT ((panel_list s).via l h) (fun x => s.panels (l x))
    ((s.own.get s.root).via l h) (y.via l h) (z.via l h) (val.via l h) (s.count.via l h) p
  exact a.x.pair (subQ a.y (constant 1))

end VertexDecision.Universal.Shear

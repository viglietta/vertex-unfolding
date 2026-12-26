import VertexMachine.Belt
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Param
variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ} {p q : A → ℚ}
open Dyadic

open Scan Cap.Plates
set_option linter.unusedSectionVars false

structure ScaleTime (w : A → Word) (s : A → Dyadic.Scale) : Prop where
  H : Qval w fun i => (s i).H
  M : Qval w fun i => (s i).M
  t : Qval w fun i => (s i).t
  rad : Qval w fun i => (s i).ε

theorem scaleTime (h : Len w n) (c : Len w m) (b : Qval w q) :
    ScaleTime w fun i => Dyadic.scale (n i) (m i) (q i) := by
  have l := mulQ (constant 4) (twoQ (h.add (Len.const 5)))
  have y := tolQ (((Len.const 3).mul h).add (Len.const 6))
  have r := mulQ (mulQ (constant 2) (castQ c)) l
  have z := maxQ (constant 10000) (divQ (mulQ (constant 480) r) (mulQ (constant 6) y))
  have t := maxQ (mulQ (constant 8) (addQ b l)) (mulQ (mulQ (constant 2) z) r)
  exact ⟨twoQ (h.add (Len.const 4)),z,t,minQ y (minQ (constant (1/16))
    (divQ (divQ (constant 1) (mulQ (constant 1000) z)) (constant 32)))⟩

theorem shiftedXY {R : A → Type} [∀ i, Fintype (R i)] {e : ∀ i, R i → Word}
    {g f : ∀ i, Layout (R i) (4*Fintype.card (R i))} {i : ∀ x, Belt (R x)}
    (t : Len w n) (b : Qval w q) (v : Fast w fun x => Print.belt (e x) (i x))
    (s : Sites w e f) (a : XY w fun x => (g x).label (n x) (i x)) :
    XY w fun x => (g x).shifted (f x) (n x) (q x) (i x) := by
  have p : Fast w fun x => e x (i x).1 := left v
  have c := Board.byPairs (f:=fun x => (i x).2) (right v)
  have l := s.site p
  have r := s.site (s.next p)
  have y := s.z p
  have z := s.z (s.next p)
  have d := subQ r.x l.x
  have h := divQ (subQ a.x l.x) d
  have j := mulQ (powQ (tolQ (bitsT t)) 3) d
  have val := subQ (addQ l.y (mulQ h (subQ r.y l.y)))
    (mulQ j (subQ b (addQ y (mulQ h (subQ z y)))))
  have test := c.post fun i => [decide (i = 0 ∨ i = 1)]
  apply xyT
  refine (Bit.branch test (a.x.pair val) a.code).change fun i => ?_
  simp only [Layout.shifted,decide_eq_true_eq]
  split <;> rfl

open Scan Cap
set_option synthInstance.maxSize 16384
variable {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
    {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
    {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
    {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


namespace PinsTime
variable (s : PinsTime w pU pK e a r k)
include s

variable {C : ∀ i, R i → Tilt.P2}
    {M : ∀ i, R i → Tilt.P2} {F : ∀ i, U i → Tilt.P2}

theorem headT (h : Len w n) (t : Len w m) (c : Maps w e (fun _ => xy) C) :
    ScaleTime w fun i => (compile (a i) (r i) (k i) (C i) (M i) (F i) (n i) (m i)).head :=
  scaleTime (Param.baseT h t)
    (subLen (s.count.add ((Len.const 212).mul s.flags.count)) (Len.const 74))
    (radiusT s.flags s.count (fun j i h b => xyT (c.call j i h b)))

variable (c : Maps w e (fun _ => xy) M) (f : Maps w pU (fun _ => xy) F)
include c f

theorem shiftedT (h : Len w n) (b : Qval w q) (d : Qval w p) :
    Maps w (fun i => Print.belt (e i)) (fun _ => xy)
      (fun i => (grid (a i) (order (k i)) (M i) (F i) (numbering (r i))).shifted
        (gridAt (a i) (order (k i)) (M i) (F i) (numbering (r i)) (p i)) (n i) (q i)) := by
  constructor
  intro B v j i l t
  have z := s.via j l
  have g := z.sitesT (c.via j l) (f.via j l) (constant 0)
  have y := z.sitesT (c.via j l) (f.via j l) (d.via j l)
  apply XY.code
  apply shiftedXY (h.via j l) (b.via j l) t y
  exact g.labelT (x:=fun x => (i x).1) (d:=fun x => (i x).2)
    (left t) (Board.byPairs (right t)) (h.via j l) ((Len.const 4).mul z.flags.count)
    (s.numberingT.call j i l t)

theorem lowT (h : Len w n) (b : Qval w q) :
    Maps w (fun i => Print.belt (e i)) (fun _ => xy)
      (fun i => (grid (a i) (order (k i)) (M i) (F i) (numbering (r i))).low (n i) (q i)) :=
  s.shiftedT c f h b (constant 0)

end PinsTime

end Param
end
end VertexMachine

import VertexMachine.Eval
import VertexMachine.PrintCodes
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

open Board (Small)
structure XY (w : A → Word) (a : A → Tilt.P2) : Prop where
  x : Qval w fun i => (a i).1
  y : Qval w fun i => (a i).2

theorem XY.via {a : A → Tilt.P2} (p : XY w a) (j : B → A) (h : Fast u fun i => w (j i)) :
    XY u fun i => a (j i) := ⟨p.x.via j h,p.y.via j h⟩

structure Rays (w : A → Word) (a : A → Dyadic.Pair) : Prop where
  x : Eval w fun i => (a i).1
  y : Eval w fun i => (a i).2

variable {a b : A → Dyadic.Pair}

theorem XY.lift {c : A → Tilt.P2} (s : XY w c) : Rays w fun i => lift (c i) :=
  ⟨Eval.atom s.x,Eval.atom s.y⟩

theorem Rays.minus (s : Rays w a) (t : Rays w b) : Rays w fun i => Dyadic.minus (a i) (b i) :=
  ⟨s.x.add t.x.neg,s.y.add t.y.neg⟩

theorem Rays.unit (s : Rays w a) : Rays w fun i => Dyadic.unit (a i) := by
  have h := ((s.x.mul s.x).add (s.y.mul s.y)).sqrt.inv
  exact ⟨h.mul s.x,h.mul s.y⟩

theorem Rays.mid (s : Rays w a) (t : Rays w b) : Rays w fun i => Dyadic.mid (a i) (b i) := by
  have h := s.minus t
  exact Rays.unit (a:=fun i => ((Dyadic.minus (a i) (b i)).2.neg,(Dyadic.minus (a i) (b i)).1))
    ⟨h.y.neg,h.x⟩

variable {k : A → ℕ} {idx : ∀ x, Fin (k x)}

theorem shiftT {e : A → Expr} (h : Len w k) (v : Ix w idx)
    (s : Len w n) (t : Len w m) (y : Qval w p) (u : Eval w e) :
    Qval w fun i => shift (idx i) (n i) (m i) (p i) (e i) := by
  obtain ⟨_,_,r⟩ := u
  have g := ((Len.const 3).mul t).add (Len.const 1)
  exact markT h v g (addQ y (mulQ (tolQ t) (r s g)))

theorem XY.choice {D : Type} {f : A → D} (v : Small w f) (g : D → A → Tilt.P2)
    (h : ∀ z, XY w (g z)) : XY w fun i => g (f i) i :=
  ⟨v _ (fun z => (h z).x),v _ (fun z => (h z).y)⟩

open Cap.Plates

variable {R : A → Type} {l : ∀ i, Layout (R i) (k i)} {e : ∀ i, R i → Word}
    {x : ∀ i, R i} {d : A → Fin 4}

structure Sites (w : A → Word) {R : A → Type} {k : A → ℕ}
    (e : ∀ i, R i → Word) (l : ∀ i, Layout (R i) (k i)) : Prop where
  next : ∀ {x : ∀ i, R i}, Fast w (fun i => e i (x i)) → Fast w fun i => e i ((l i).along (x i))
  prev : ∀ {x : ∀ i, R i}, Fast w (fun i => e i (x i)) → Fast w fun i => e i ((l i).back (x i))
  twin : ∀ {x : ∀ i, R i}, Fast w (fun i => e i (x i)) → Fast w fun i => e i ((l i).twin (x i))
  site : ∀ {x : ∀ i, R i}, Fast w (fun i => e i (x i)) → XY w fun i => (l i).xy (x i)
  z : ∀ {x : ∀ i, R i}, Fast w (fun i => e i (x i)) → Qval w fun i => (l i).z (x i)

theorem Sites.raysT (h : Sites w e l) (v : Fast w fun i => e i (x i)) (c : Fin 4) :
    Rays w fun i => ray (l i).along (l i).back (l i).twin (l i).xy (x i,c) := by
  have a := ((h.site v).lift.minus (h.site (h.next v)).lift).unit
  have t := h.next (h.twin v)
  have b := ((h.site (h.next t)).lift.minus (h.site t).lift).unit
  rcases phases c with rfl|rfl|rfl|rfl
  · have r := h.next (h.prev v)
    exact ((h.site (h.next r)).lift.minus (h.site r).lift).unit
  · exact a
  · exact a.mid (a.mid b)
  · exact a.mid b

theorem Sites.labelT (h : Sites w e l) (v : Fast w fun i => e i (x i)) (c : Small w d)
    (z : Len w n) (b : Len w k) (r : Ix w fun i => (l i).index (x i,d i)) :
    XY w fun i => (l i).label (n i) (x i,d i) := by
  let src (i : A) := (l i).xy (if d i = 0 then x i else (l i).along (x i))
  have f : XY w src := XY.choice c (fun j i =>
    (l i).xy (if j = 0 then x i else (l i).along (x i))) (fun j => by
      by_cases q : j = 0
      · simp only [q,↓reduceIte]; exact h.site v
      · simp only [q,↓reduceIte]; exact h.site (h.next v))
  have s := ((Len.const 2).mul z).add (Len.const 1)
  have t := bitsT z
  let g (j : Fin 4) (i : A) := ray (l i).along (l i).back (l i).twin (l i).xy (x i,j)
  exact ⟨c (fun j i => ratWord (shift ((l i).index (x i,d i)) (2*n i+1)
    (Jet.bits (n i)) (src i).1 (g j i).1)) (fun j => shiftT b r s t f.x (h.raysT v j).x),
    c (fun j i => ratWord (shift ((l i).index (x i,d i)) (2*n i+1)
    (Jet.bits (n i)) (src i).2 (g j i).2)) (fun j => shiftT b r s t f.y (h.raysT v j).y)⟩

end Param
end
end VertexMachine

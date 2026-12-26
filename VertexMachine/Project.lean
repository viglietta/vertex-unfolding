import VertexMachine.Paths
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

open Tilt Scan
def xy := Board.prod ratWord ratWord

theorem XY.code {a : A → P2} (s : XY w a) : Fast w fun i => xy (a i) :=
  s.x.pair s.y

theorem xyT {a : A → P2} (s : Fast w fun i => xy (a i)) : XY w a :=
  ⟨left s,right s⟩

theorem spinT {x : A → P2} (s : XY w x) (r : ℚ) :
    XY w fun i => spin r (x i) := by
  have c := constant (w:=w) (cosine r)
  have t := constant (w:=w) (Tilt.scale r)
  exact ⟨subQ (mulQ c s.x) (mulQ t s.y),addQ (mulQ t s.x) (mulQ c s.y)⟩

theorem scaleT (d : Qval w q) : Qval w fun i => Tilt.scale (q i) :=
  divQ (mulQ (constant 2) d) (addQ (constant 1) (powQ d 2))

theorem compressT {v : A → P3} (d : Qval w q) (z : QXYZ w v) :
    QXYZ w fun i => compress (q i) (v i) :=
  ⟨z.x,mulQ (scaleT d) z.y,z.z⟩

theorem planT {x y : A → P2} (d : Qval w q) (v : XY w x) (b : XY w y) :
    QXYZ w fun i => plan (q i) (x i) (y i) := by
  have t := powQ d 2
  have u := constant (w:=w) 1
  have z := mulQ (constant 2) t
  have w1 := divQ (addQ (mulQ v.x b.x) (mulQ v.y b.y))
    (addQ u (mulQ t (addQ (powQ v.x 2) (powQ v.y 2))))
  have y1 := subQ b.y (mulQ (mulQ z v.y) w1)
  have c := divQ (subQ u t) (addQ u t)
  exact ⟨subQ b.x (mulQ (mulQ z v.x) w1),addQ y1 (mulQ (subQ u t) w1),
    addQ (mulQ (negQ c) y1) (mulQ (scaleT d) (mulQ (mulQ (constant 2) d) w1))⟩

theorem sumXYZ {X : A → Type} [∀ x, Fintype (X x)]
    {c : ∀ x, X x → Word} {d : ∀ x, X x ≃ Fin (Fintype.card (X x))}
    (h : Names w c d) {f : ∀ x, X x → P3}
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      QXYZ v (fun x => f (j x) (i x))) : QXYZ w fun x => ∑ i, f x i := by
  constructor <;> simp only [Prod.fst_sum,Prod.snd_sum]
  · exact sumNames h (fun j i a b => (s j i a b).x)
  · exact sumNames h (fun j i a b => (s j i a b).y)
  · exact sumNames h (fun j i a b => (s j i a b).z)

theorem plusXYZ {x y : A → P3} (h : QXYZ w x) (v : QXYZ w y) :
    QXYZ w fun i => x i + y i := ⟨addQ h.x v.x,addQ h.y v.y,addQ h.z v.z⟩

theorem minusXYZ {x y : A → P3} (h : QXYZ w x) (v : QXYZ w y) :
    QXYZ w fun i => x i - y i := ⟨subQ h.x v.x,subQ h.y v.y,subQ h.z v.z⟩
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
variable {M : ∀ i, R i → Tilt.P2} {F : ∀ i, U i → Tilt.P2}
    (c : Maps w e (fun _ => xy) M) (f : Maps w pU (fun _ => xy) F)
include c f

theorem projectT {x : ∀ i, R i} (v : Fast w fun i => e i (x i)) (d : Qval w q) :
    QXYZ w fun i => projection (a i) (order (k i)) (M i) (F i) (q i) (x i) := by
  unfold projection
  have own := s.own.get v
  have b := planT d (xyT (f.get own)) (xyT (c.get v))
  apply plusXYZ b
  apply sumXYZ s.arms
  intro B u j i h t
  have z := d.via j h
  have l := planT z (xyT (f.call j _ h (s.lhs.call j i h t)))
    (xyT (c.call j _ h (s.first.call j i h t)))
  have r1 := planT z (xyT (f.call j _ h (s.rhs.call j i h t)))
    (xyT (c.call j _ h (s.last.call j i h t)))
  have g := (s.via j h).sideT t (own.via j h)
  apply Print.fromCode
  refine (g.branch (Fast.const (Print.xyz 0)) (Print.toCode (minusXYZ l r1))).change fun z => ?_
  dsimp only
  split <;> rfl

theorem sitesT (d : Qval w q) :
    Sites w e fun i => gridAt (a i) (order (k i)) (M i) (F i) (numbering (r i)) (q i) := by
  refine ⟨fun v => s.along.get v,fun v => s.back.get v,fun v => s.back.get (s.hopT.get v),?_,?_⟩
  · intro x v
    have b := s.projectT c f v d
    exact ⟨b.x,b.y⟩
  · intro x v
    exact (s.projectT c f v d).z

end PinsTime

end Param
end
end VertexMachine

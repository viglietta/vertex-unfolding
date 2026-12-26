import VertexMachine.PrintChoice
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod Small)
open Param (constant)
open DiskMap
namespace Print
variable {A B : Type} {w : A → Word} {u : B → Word}

structure Chart (w : A → Word) (z : A → Alg.Frame) : Prop where
  p : ∀ k, QXYZ w (fun x => (z x).p k)
  m : Qval w (fun x => (z x).m)
  q : Qval w (fun x => (z x).q)
  t : Qval w (fun x => (z x).t)
  r : Qval w (fun x => (z x).rank)

namespace Chart
variable {z : A → Alg.Frame}

theorem via (a : Chart w z) (j : B → A) (s : Fast u (fun b => w (j b))) :
    Chart u fun b => z (j b) :=
  ⟨fun k => (a.p k).via j s,a.m.via j s,a.q.via j s,a.t.via j s,a.r.via j s⟩

theorem sign (a : Chart w z) (i : Fin 6) :
    Qval w fun x => Alg.sign (z x).p (Alg.perm i) := by
  have p := Param.less (a.p (Alg.perm i 1)).x (a.p (Alg.perm i 2)).x
  refine (p.branch (constant 1) (constant (-1))).change fun _ => ?_
  simp only [Alg.sign,decide_eq_true_eq]
  split <;> rfl

theorem select (a : Chart w z) : Small w fun x => Alg.first (Alg.eligible (z x).p) := by
  apply firstSmall
  intro i
  have s := a.sign i
  have l := (a.p (Alg.perm i 0)).x
  have m := (a.p (Alg.perm i 1)).x
  have r := (a.p (Alg.perm i 2)).x
  have b := mulQ s (subQ r m)
  have c := mulQ s (subQ m l)
  refine (band (Param.less (constant 0) b) (bneg (Param.less c b))).change fun x => ?_
  congr 1

theorem order (a : Chart w z) (k : Fin 3) :
    Small w fun x => (z x).order k := a.select.map fun i => Alg.perm i k

theorem hand (a : Chart w z) : V w fun x => (z x).hand :=
  a.select (fun i x => ratWord (Alg.sign (z x).p (Alg.perm i))) (a.sign)

theorem base (a : Chart w z) (k : Fin 3) : Vals w fun x => (z x).base k :=
  chooseXYZ (a.order k) (p:=fun i x => (z x).p i) a.p

theorem origin (a : Chart w z) (i : Index) : Vals w fun x => (z x).origin i :=
  a.base (DiskMap.orig i)

theorem E (a : Chart w z) : V w fun x => (z x).E :=
  mulQ a.hand (subQ (a.base 1).x (a.base 0).x)
theorem F (a : Chart w z) : V w fun x => (z x).F :=
  mulQ a.hand (subQ (a.base 2).x (a.base 1).x)
theorem slope (a : Chart w z) : V w fun x => (z x).slope :=
  divQ (subQ (a.base 2).y (a.base 0).y) (addQ a.E a.F)
theorem offset (a : Chart w z) : V w fun x => (z x).offset :=
  divQ (subQ (subQ (a.base 1).y (a.base 0).y) (mulQ a.slope a.E)) a.E
theorem bias (a : Chart w z) (j : Fin 4) : V w fun x => (z x).bias j :=
  addQ (divQ (subQ (subQ (mulQ (constant 2) a.r) a.q) (constant 1)) (mulQ (constant 2) a.q))
    (divQ (constant j.val) (mulQ (constant 60) a.q))
theorem vx (a : Chart w z) (i : Index) : V w fun x => (z x).vx i :=
  divQ (mulQ a.m (constant (node i).x)) (constant 3000)
theorem vy (a : Chart w z) (j : Fin 4) (i : Index) : V w fun x => (z x).vy j i :=
  addQ (addQ (a.bias j) (mulQ a.slope (a.vx i)))
    (divQ (mulQ (mulQ a.offset a.m) (addQ (constant (node i).y)
      (mulQ (constant (node i).rise) (subQ (divQ a.E a.F) (constant 1))))) (constant 3000))

theorem atLevel (a : Chart w z) {p : A → Alg.T} {t X Y : A → Alg.Q}
    (h : Vals w p) (s : V w t) (b : V w X) (c : V w Y) :
    Vals w fun x => Alg.Frame.atLevel (p x) (t x) (X x) (Y x) (Alg.grad (z x).p) := by
  have P := a.p 0
  have Q := a.p 1
  have R := a.p 2
  have d := subQ (mulQ (subQ Q.x P.x) (subQ R.y P.y)) (mulQ (subQ Q.y P.y) (subQ R.x P.x))
  have g := divQ (subQ (mulQ (subQ Q.z P.z) (subQ R.y P.y))
    (mulQ (subQ Q.y P.y) (subQ R.z P.z))) d
  have f := divQ (subQ (mulQ (subQ Q.x P.x) (subQ R.z P.z))
    (mulQ (subQ Q.z P.z) (subQ R.x P.x))) d
  exact ⟨addQ h.x (mulQ s b),addQ h.y (mulQ s c),
    addQ h.z (mulQ s (addQ (addQ (constant 1) (mulQ g b)) (mulQ f c)))⟩

theorem panel (a : Chart w z) (j : Fin 4) (i : Index) {t : A → ℚ} (s : Qval w t) :
    Vals w fun x => (z x).panel j i (t x) :=
  a.atLevel (a.origin i) (t:=fun x => Alg.Q.read (t x))
    (X:=fun x => (z x).hand*(z x).vx i) s (mulQ a.hand (a.vx i)) (a.vy j i)

theorem top (a : Chart w z) (j : Fin 4) (k : Fin 29) {t : A → ℚ} (s : Qval w t) :
    Vals w fun x => (z x).top j k (t x) :=
  a.atLevel (a.base 0) (t:=fun x => Alg.Q.read (t x)) (X:=fun _ => Alg.Q.read 0)
    (Y:=fun x => (z x).bias j + Alg.Q.read k.val / (Alg.Q.read 200*Alg.Q.read (z x).q))
    s (constant 0) (addQ (a.bias j) (divQ (constant k.val) (mulQ (constant 200) a.q)))

theorem tip (a : Chart w z) (j : Fin 4) {t : A → ℚ} (s : Qval w t) :
    Small w fun x => (z x).tipIdx j (t x) := by
  apply firstSmall
  intro k
  apply allSmall (List.finRange 28)
  intro i
  have b := a.panel j i a.t
  have c := a.panel j (next i) a.t
  apply neZero
  exact addQ (orient b c (a.top j k s))
    (mulQ (divQ (orient b c (a.origin i)) a.t) (subQ s a.t))

end Chart
end Print

end
end VertexMachine

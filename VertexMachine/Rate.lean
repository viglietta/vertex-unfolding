import VertexMachine.PrintAngles
import VertexMachine.Pins
import VertexMachine.Project
import VertexDecision.DyadicProgram

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open VertexDecision VertexDecision.Dyadic Cap Cap.Plates
namespace VertexMachine.Param
open Board (prod Small)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {u : B → Word}
    {n m r : A → ℕ} {p q : A → ℚ} {v : A → Input} {f : ∀ x, Fin (m x) → Input}

def rateInput (v : Input) := prod ratWord (prod ratWord ratWord) (v.dx,v.dy,v.drift)
def rateRow {m : ℕ} : Row m → Word := Print.opt (prod key (prod Print.bit Print.bit))

theorem rateRow_inj {m : ℕ} : Function.Injective (@rateRow m) :=
  Print.optInj (Source.prod_inj Source.key_inj (Source.prod_inj Print.bitInj Print.bitInj))

theorem rateRows (h : Len w m) : Print.All w (D:=fun x => Row (m x)) (fun _ => rateRow) := by
  have z : Print.All w (D:=fun _ => Bool) (fun _ => Print.bit) :=
    ⟨fun _ => [false,true],Fast.const _,by intro x i; cases i <;> simp⟩
  exact Print.allOpt (Print.allPair (Print.allFin h) (Print.allPair z z))

theorem rateTrials (h : Len w m) : Len w (fun x => trials (m x)) := by
  have p := (h.mul (Len.const 4)).add (Len.const 1)
  exact (p.mul p).add (Len.const 1)

theorem rateBase (a : Len w n) (b : Qval w p) (c : Fast w fun x => rateInput (v x)) :
    Qval w (fun x => Dyadic.base (n x) (p x) (v x)) := by
  have k := (a.times 2).add (Len.const 4)
  have dx : Qval w (fun x => (v x).dx) := left c
  have dy : Qval w (fun x => (v x).dy) := left (right c)
  have d := divQ (powQ (mulQ (constant 2) b) 2) (addQ (mulQ dx dx) (mulQ dy dy))
  exact addQ (rootT k d) (mulQ (constant 2) (tolQ k))

theorem rateTrial {i : ∀ x, Fin (trials (m x))}
    (a : Len w n) (b : Len w m) (c : Fast w fun x => key (i x)) :
    Qval w (fun x => trial (i x) (n x)) :=
  mulQ (addQ (castQ (n:=fun x => (i x).val) c) (constant 1))
    (tolQ (((a.times 3).add (b.times 3)).add (Len.const 14)))

theorem rateOrigin {k : ∀ x, Row (m x)}
    (a : Len w n) (b : Qval w p) (c : Maps w (fun _ => key) (fun _ => rateInput) f)
    (d : Fast w (fun x => rateRow (k x))) :
    Qval w (fun x => origins (n x) (p x) (f x) (k x)) := by
  apply Print.optCase (i:=k) (d:=fun _ => prod key (prod Print.bit Print.bit))
    (f:=fun x k => ratWord (origins (n x) (p x) (f x) k)) d (constant 0)
  intro B u j z hw hz
  have e := c.call j (fun x => (z x).1) hw (left hz)
  have r := rateBase (a.via j hw) (b.via j hw) e
  have dx : Qval u (fun x => (f (j x) (z x).1).dx) := left e
  have drift : Qval u (fun x => (f (j x) (z x).1).drift) := right (right e)
  have i := Small.bit (f:=fun x => (z x).2.1) (left (right hz))
  have l := Small.bit (f:=fun x => (z x).2.2) (right (right hz))
  have y : Qval u (fun x => (WallLine.code 0 (z x).2.1 (z x).2.2:ℚ)) :=
    (i.prod l).post (fun t => ratWord (WallLine.code 0 t.1 t.2))
  exact subQ (mulQ (mulQ y r) dx) drift

theorem rateSlope {k : ∀ x, Row (m x)} (d : Fast w (fun x => rateRow (k x))) :
    Qval w (fun x => (slope (k x) : ℚ)) := by
  apply Print.optCase (i:=k) (d:=fun _ => prod key (prod Print.bit Print.bit))
    (f:=fun _ k => ratWord (slope k)) d
      ((constant 0).change fun x => by simp [slope])
  intro B u j z _ hz
  have i := Small.bit (f:=fun x => (z x).2.1) (left (right hz))
  have l := Small.bit (f:=fun x => (z x).2.2) (right (right hz))
  have y : Qval u (fun x => (WallLine.code 0 (z x).2.1 (z x).2.2:ℚ)) :=
    (i.prod l).post (fun t => ratWord (WallLine.code 0 t.1 t.2))
  have a := castQ (n:=fun x => (z x).1.val) (left hz)
  exact (mulQ y (addQ (mulQ (constant 2) a) (constant 1))).change fun x => by
    simp [slope,Dyadic.code_mul (z x).1.val]

theorem rateAffine {k : ∀ x, Row (m x)} {i : ∀ x, Fin (trials (m x))}
    (a : Len w n) (m' : Len w m) (b : Qval w p) (c : Maps w (fun _ => key) (fun _ => rateInput) f)
    (t : Fast w (fun x => key (i x))) (d : Fast w (fun x => rateRow (k x))) :
    Qval w (fun x => affine (origins (n x) (p x) (f x)) (n x) (i x) (k x)) :=
  addQ (rateOrigin a b c d) (mulQ (rateSlope d) (rateTrial a m' t))

end
end VertexMachine.Param

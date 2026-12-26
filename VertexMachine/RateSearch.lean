import VertexMachine.Rate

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

theorem ratePair {k l : ∀ x, Row (m x)} {i : ∀ x, Fin (trials (m x))}
    (a : Len w n) (m' : Len w m) (b : Qval w p) (c : Maps w (fun _ => key) (fun _ => rateInput) f)
    (t : Fast w (fun x => key (i x))) (d : Fast w (fun x => rateRow (k x)))
    (e : Fast w (fun x => rateRow (l x))) :
    Bit w (fun x => decide (affine (origins (n x) (p x) (f x)) (n x) (i x) (k x) =
      affine (origins (n x) (p x) (f x)) (n x) (i x) (l x) → k x = l x)) := by
  have g := (rateAffine a m' b c t d).eq (rateAffine a m' b c t e)
  have q := d.eq e
  refine (g.branch q (Bit.const true)).change fun x => ?_
  simp only [Print.ratInj.eq_iff,rateRow_inj.eq_iff,decide_eq_true_eq]
  split <;> simp_all

theorem rateCheck {i : ∀ x, Fin (trials (m x))}
    (a : Len w n) (m' : Len w m) (b : Qval w p) (c : Maps w (fun _ => key) (fun _ => rateInput) f)
    (t : Fast w (fun x => key (i x))) :
    Bit w (fun x => decide (∀ k l, affine (origins (n x) (p x) (f x)) (n x) (i x) k =
      affine (origins (n x) (p x) (f x)) (n x) (i x) l → k = l)) := by
  apply Print.Family.every (rateRows m')
  intro B u j k hw hk
  apply Print.Family.every ((rateRows m').via j hw)
  intro C y r l hq hl
  let s := fun x => j (r x)
  have z : Fast y (fun x => w (s x)) := hw.via r hq
  exact ratePair (a.via s z) (m'.via s z) (b.via s z) (c.via s z)
    (t.via s z) (hk.via r hq) hl

theorem rateChoose (a : Len w n) (m' : Len w m) (b : Qval w p)
    (c : Maps w (fun _ => key) (fun _ => rateInput) f) :
    Fast w fun x => key (Dyadic.choose (origins (n x) (p x) (f x)) (n x)) := by
  apply Print.findCode (enum (rateTrials m'))
    (p:=fun x i => decide (∀ k l, affine (origins (n x) (p x) (f x)) (n x) i k =
      affine (origins (n x) (p x) (f x)) (n x) i l → k = l))
    (out:=fun _ z => key (z.getD ⟨0,Nat.succ_pos _⟩))
  · intro B u j i hw hi
    exact rateCheck (a.via j hw) (m'.via j hw) (b.via j hw) (c.via j hw) hi
  · exact Fast.const (rep 0)
  · intro B u j i hw hi
    exact hi

theorem rateT (a : Len w n) (m' : Len w m) (b : Qval w p)
    (c : Maps w (fun _ => key) (fun _ => rateInput) f) :
    Maps w (fun _ => key) (fun _ => ratWord) (fun x => rate (n x) (p x) (f x)) := by
  constructor
  intro B u j k hw hk
  have e := c.call j k hw hk
  have dx : Qval u (fun x => (f (j x) (k x)).dx) := left e
  have d := rateTrial (a.via j hw) (m'.via j hw) ((rateChoose a m' b c).via j hw)
  have r := castQ (n:=fun x => (k x).val) hk
  exact addQ (rateBase (a.via j hw) (b.via j hw) e)
    (divQ (mulQ (addQ (mulQ (constant 2) r) (constant 1)) d) dx)

end
end VertexMachine.Param

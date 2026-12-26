import VertexMachine.SourceCorrect
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.RealSystem
namespace VertexMachine.Source
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}

open Circuit
open Board (sum)
variable {P Q : (x : A) → Plan (Fin (n x))}

open ETR
variable {t r : (x : A) → Term (Fin (n x))} {f g : (x : A) → Formula (Fin (n x))}
  {z : A → ℤ} {v : A → Word} {b : A → Bool}

variable {k i : A → ℕ}

def cell {n : ℕ} (a : Cell n) := pairWords (ar a.1) (fo a.2)
def page (n : ℕ) (v : Word) (k : ℕ) :=
  encodeList ((List.finRange (v.length+1)).map (fun j => cell (chart n v k j.val)))

abbrev Available (w : A → Word) (n : A → ℕ) (v : A → Word) (k : A → ℕ) :=
  Fast w fun x => page (n x) (v x) (k x)

theorem lookupT (h : Available w n v k) (p : Fast w v) (q : Len w i) :
    Fast w fun x => cell (chart (n x) (v x) (k x) (i x)) := by
  let r (x : A) := List.finRange ((v x).length+1)
  have t : Rows w r (fun x j => cell (chart (n x) (v x) (k x) j.val)) := h
  let j (x : A) : Fin (r x).length := ⟨min (i x) (v x).length, by simp [r]⟩
  apply (Rows.pick t j (len_min q p.len)).change
  intro x
  simp [r,j,chart_cap,List.get_eq_getElem]

theorem lookupAr (h : Available w n v k) (p : Fast w v) (q : Len w i) :
    TRead w (fun x => (chart (n x) (v x) (k x) (i x)).1) := VertexMachine.left (lookupT h p q)
theorem lookupFo (h : Available w n v k) (p : Fast w v) (q : Len w i) :
    FRead w (fun x => (chart (n x) (v x) (k x) (i x)).2) := VertexMachine.right (lookupT h p q)

theorem readArT (a : Len w n) (h : Available w n v k) (p : Fast w v) (q : Len w i) :
    TRead w (fun x => readAr (chart (n x) (v x) (k x)) (v x) (i x)) := by
  have u := p.drop q
  have s := q.add (Len.const 2)
  have j := q.add (Len.const 3)
  have b := lookupAr h p s
  have d := lookupAr h p (s.add (arWord b).len)
  have f := lookupAr h p j
  have g := lookupAr h p (j.add (arWord f).len)
  have r := arInt a (emitInt (intValT u.tail.tail))
  have t := safeVarT a (u.tail.tail.capped a)
  exact arBranch u.sign
    (arBranch u.tail.sign (arMul b d) (arBranch u.tail.tail.sign (arSub f g) (arAdd f g)))
    (arBranch u.tail.sign r t)

theorem readFoT (h : Available w n v k) (p : Fast w v) (q : Len w i) :
    FRead w (fun x => readFo (chart (n x) (v x) (k x)) (v x) (i x)) := by
  have u := p.drop q
  have s := q.add (Len.const 2)
  have j := q.add (Len.const 3)
  have b := lookupFo h p s
  have d := lookupFo h p (s.add (foWord b).len)
  have f := lookupFo h p j
  have g := lookupFo h p (j.add (foWord f).len)
  have r := lookupAr h p j
  have t := lookupAr h p (j.add (arWord r).len)
  exact foBranch u.sign
    (foBranch u.tail.sign (foOr b d) (foBranch u.tail.tail.sign (foAnd f g) (foLt r t)))
    (foBranch u.tail.sign (foBranch u.tail.tail.sign (foLe r t) (foEq r t)) (foConst u.tail.tail.sign))

theorem updateT (a : Len w n) (h : Available w n v k) (p : Fast w v) (q : Len w i) :
    Fast w (fun x => cell (chart (n x) (v x) (k x+1) (i x))) := by
  have r := readArT a h p q
  have t := readFoT h p q
  exact (arBranch (atMost (arWord r).len p.len) r (zeroTerm a)).pair
    (foBranch (atMost (foWord t).len p.len) t (foConst (Bit.const false)))

theorem pageT (a : Len w n) (h : Available w n v k) (p : Fast w v) :
    Available w n v (fun x => k x+1) := by
  apply Rows.transform (enum (p.len.add (Len.const 1))) (d:=fun x j =>
    cell (chart (n x) (v x) (k x+1) j.val))
  intro B u j i b e
  exact updateT (a.via j b) (h.via j b) (p.via j b) e


end
end VertexMachine.Source

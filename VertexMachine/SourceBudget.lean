import VertexMachine.SourceLookup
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


def bound (n m : ℕ) := 40*(n+12*m+1)*(n+12*m+1)+(4*m+2)
def limit (n y : ℕ) := (2*(3*bound n (y+6)+1)+1)*(y+1)

theorem limitT (h : Len w n) (p : Len w m) :
    Len w (fun x => limit (n x) (m x)) := by
  have y := p.add (Len.const 6)
  have z := (h.add (Len.times 12 y)).add (Len.const 1)
  have u := ((Len.times 40 z).mul z).add ((Len.times 4 y).add (Len.const 2))
  exact ((Len.times 2 ((Len.times 3 u).add (Len.const 1))).add (Len.const 1)).mul (p.add (Len.const 1))

theorem ar_size {n m : ℕ} (t : Term (Fin n)) (h : (Binary.term t).length ≤ m) :
    (ar t).length ≤ bound n m := by
  have w := (Binary.term_size t).1.trans h
  have z := by_weight t
  have p : (Plan.arith t).make.cost ≤ 12*m := by rw [Plan.arith_ok];omega
  have b := pack_size _ p
  rw [ar,pairWords_length,pairWords_length,rep,List.length_replicate,bound]
  omega

theorem fo_size {n m : ℕ} (f : Formula (Fin n)) (h : (Binary.body f).length ≤ m) :
    (fo f).length ≤ bound n m := by
  have w := (Binary.body_size f).1.trans h
  have z := by_mass f
  have p : (Plan.code f).make.cost ≤ 12*m := by rw [Plan.code_ok];omega
  have b := pack_size _ p
  rw [fo,pairWords_length,pairWords_length,rep,List.length_replicate,bound]
  omega

theorem update_size {n : ℕ} (q : Chart n) (v : Word) (i : ℕ) :
    (cell (update q v i)).length ≤ 3*bound n (v.length+6)+1 := by
  have a : (Binary.term (floorAr v (readAr q v i))).length ≤ v.length+6 := by
    rw [floorAr]
    split
    · simp_all only [decide_eq_true_eq];omega
    · change 6 ≤ v.length+6;omega
  have b : (Binary.body (floorFo v (readFo q v i))).length ≤ v.length+6 := by
    rw [floorFo]
    split
    · simp_all only [decide_eq_true_eq];omega
    · change 3 ≤ v.length+6;omega
  have s := ar_size _ a
  have t := fo_size _ b
  simp only [update,cell,pairWords_length]
  omega

theorem page_size (n : ℕ) (v : Word) (k : ℕ) :
    (page n v (k+1)).length ≤ limit n v.length := by
  have s := list_size (f:=fun i => cell (chart n v (k+1) i.val))
    (List.finRange (v.length+1)) (k:=3*bound n (v.length+6)+1)
    (fun i => update_size _ _ _)
  rw [List.length_finRange] at s
  exact s

theorem evaluateT (a : Len w n) (p : Fast w v) :
    FRead w (fun x => (chart (n x) (v x) (v x).length 0).2) := by
  have start : Available w n v (fun _ => 0) := by
    apply Rows.transform (enum (p.len.add (Len.const 1)))
      (d:=fun x j => cell (chart (n x) (v x) 0 j.val))
    intro B u j i t _
    exact (zeroTerm (a.via j t)).pair (foConst (n:=fun x => n (j x)) (Bit.const false))
  have h := iterateBounded (value:=fun x k => page (n x) (v x) k) p.len
    (limitT a p.len) start
    (fun x k => by rw [rep,List.length_replicate]; exact page_size _ _ _)
    (fun j k t e => pageT (k:=k) (a.via j t) e (p.via j t))
  exact lookupFo h p (Len.const 0)


end
end VertexMachine.Source

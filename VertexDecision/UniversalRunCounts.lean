import VertexDecision.UniversalSnap
import VertexDecision.UniversalTimeRank

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Universal

namespace VertexMachine.UniversalRun
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word}

structure Counts where
  plates : ℕ
  arity : ℕ
  pins : ℕ
  welds : ℕ
  bits : ℕ

def Counts.size (c : Counts) := budget c.plates c.arity c.pins c.welds c.bits

def Counts.code (encode : ℕ → Word) (c : Counts) :=
  pairWords (encode c.plates) (pairWords (encode c.arity)
    (pairWords (encode c.pins) (pairWords (encode c.welds) (encode c.bits))))

def Counts.ofBoard {F : Type} [Fintype F] (D : VertexDecision.Universal.Board F) (k l : ℕ) :
    Counts := ⟨Fintype.card F,k,D.pins.length,D.welds.length,l⟩

theorem Counts.limit {F : Type} [Fintype F] (D : VertexDecision.Universal.Board F) (k l : ℕ) :
    (ofBoard D k l).size = D.limit k l := rfl

section
variable {n k p r l : A → ℕ}

private theorem calculus (P : (A → ℕ) → Prop)
    (c : ∀ j, P (fun _ => j))
    (a : ∀ {x y}, P x → P y → P (fun i => x i + y i))
    (m : ∀ {x y}, P x → P y → P (fun i => x i * y i))
    (N : P n) (K : P k) (J : P p) (R : P r) (L : P l) :
    P fun i => budget (n i) (k i) (p i) (r i) (l i) := by
  have pair := a (m (a (m (c 48) K) (c 2)) K) (c 1)
  have table := a (m (a (m (a (m (c 3) pair) (c 14)) N) (c 2)) N) (c 1)
  have cost := a (a (a (m (c 40) N) (c 1)) (a (a (a (m (c 40) J) (c 1)) table) (c 1))) (c 1)
  have total := m (a N (a (m N (c 2)) (m N N))) (c 2)
  have box := a (a N L) (c 2)
  have s := m (c 15) (a (a total (m cost (a (m (c 6) L) (c 12)))) (c 1))
  have t := m (c 8) (m (a (a box L) (c 1)) (a cost (c 1)))
  exact a (c 17) (a (a s (m (c 4) R)) t)

theorem budgetT (N : Len w n) (K : Len w k) (J : Len w p) (R : Len w r) (L : Len w l) :
    Len w fun i => budget (n i) (k i) (p i) (r i) (l i) :=
  calculus (Len w) Len.const (fun x y => x.add y) (fun x y => x.mul y) N K J R L

abbrev BNat (w : A → Word) (n : A → ℕ) := Qval w fun x => (n x : ℚ)

theorem budgetBinaryT (N : BNat w n) (K : BNat w k) (J : BNat w p) (R : BNat w r)
    (L : BNat w l) :
    BNat w fun i => budget (n i) (k i) (p i) (r i) (l i) :=
  calculus (BNat w) (fun j => Fast.const _)
    (fun x y => (addQ x y).change fun i => by simp)
    (fun x y => (mulQ x y).change fun i => by simp) N K J R L

theorem readBNat (h : Fast w fun x => Binary.number (n x)) : BNat w n := by
  have r : Fast w (fun x => Binary.integer (n x : ℤ)) :=
    ((Fast.const [false]).cat h).change fun x => by simp [Binary.integer]
  exact (readZ (whole r)).change fun x => by simp

theorem writeBNat (h : BNat w n) : Fast w fun x => Binary.number (n x) := by
  have r : Zval w (fun x => (n x : ℤ)) := h.change fun x => by simp
  exact (emitInt r).tail.change fun x => by simp [Binary.integer]

end

theorem countT : Len (Counts.code rep) Counts.size := by
  have x := Fast.self (Counts.code rep)
  exact budgetT (n:=Counts.plates) (k:=Counts.arity) (p:=Counts.pins) (r:=Counts.welds)
    (l:=Counts.bits) (left x) (left (right x)) (left (right (right x)))
    (left (right (right (right x)))) (right (right (right (right x))))

theorem binaryCountT :
    Fast (Counts.code Binary.number) fun x => Binary.number x.size := by
  have x := Fast.self (Counts.code Binary.number)
  apply writeBNat
  exact budgetBinaryT (n:=Counts.plates) (k:=Counts.arity) (p:=Counts.pins) (r:=Counts.welds)
    (l:=Counts.bits) (readBNat (left x)) (readBNat (left (right x)))
    (readBNat (left (right (right x)))) (readBNat (left (right (right (right x)))))
    (readBNat (right (right (right (right x)))))

theorem scheduleT :
    Fast (Counts.code rep) fun x =>
      pairWords (Binary.number x.size) (encodeList ((List.range (x.size+4)).map Binary.number)) := by
  have h := Universal.rangeT (countT.add (Len.const 4))
  exact (emitNat countT).pair
    (Rows.transform h (d:=fun _ => Binary.number) fun _ k _ b => emitNat (n:=k) b)

end
end VertexMachine.UniversalRun


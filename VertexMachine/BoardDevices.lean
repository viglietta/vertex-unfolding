import VertexMachine.BoardFinite

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.Trace VertexDecision.Trace.Build VertexDecision.Scan

namespace VertexMachine.Board
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {n m : A → ℕ} {u : B → Word}

abbrev Flags := Fin 6 × Fin 8 × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

def press : Flags → Option Device
  | (0,a,t,z,_,b,_,_,_,_) =>
    if a.val < 4 then testPin a
    else if t ∧ z then
      if a = 4 then some (.check .low) else if a = 5 then some (.check .high)
      else if b then
        if a = 6 then some (.check .lower) else some (.check .upper)
      else none
    else none
  | (1,a,_,_,_,_,_,_,_,_) => testPin a
  | (2,a,_,_,_,_,_,_,_,_) => pair .zero a
  | (3,a,t,_,e,_,_,d,b,c) =>
    if t ∧ e then pair .slant a
    else if d then pair .slant a
    else if b then if a = 0 then some (.bar true) else none
    else if c then if a = 0 then some (.bar false) else none
    else none
  | (4,a,_,_,_,_,_,_,_,_) => pair .slant a
  | (5,a,_,_,_,_,s,_,_,_) => if s then pair .slant a else none

section
variable {m n : ℕ} (Q : Fin m → Equation (Fin n))

def flags (f : Fin 6) (a : Fin 8) (i j : ℕ) : Flags :=
  (f,a,decide (i<n),decide (j=0),decide (i=j),
   decide (VertexDecision.Array.Task.unit i ∈ schedule Q),decide (VertexDecision.Array.Task.sum i j ∈ schedule Q),
   decide (VertexDecision.Array.Task.diagonal i j ∈ schedule Q),
   decide (VertexDecision.Array.Task.bar i j true ∈ schedule Q),decide (VertexDecision.Array.Task.bar i j false ∈ schedule Q))

theorem press_ok (f : Fin 6) (a : Fin 8) (i j : ℕ) :
    press (flags Q f a i j) = Build.code Q (slotAt f i j) a := by
  fin_cases f <;> simp [press, flags, Build.code, slotAt, ←chosen, VertexDecision.Array.Task.slot]
  · by_cases e : j = 0
    · rw [e]
    · simp [e]
  · cases e : VertexDecision.Array.Task.choose Q (.diagonal i j) with
    | none => simp
    | some t =>
      have hit := (VertexDecision.Array.Task.source e).2
      cases t with
      | bar _ _ b =>
        simp only [VertexDecision.Array.Task.slot,Slot.diagonal.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        cases b <;> simp
      | diagonal _ _ =>
        simp only [VertexDecision.Array.Task.slot,Slot.diagonal.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        simp
      | _ => contradiction

end

variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}
variable {r : B → A} {i j : B → ℕ} {f : B → Fin 6} {a : B → Fin 8}

theorem devices (h : EquationTime w Q) (hw : Fast u (fun x => w (r x)))
    (hi : Len u i) (hj : Len u j) (hf : Small u f) (ha : Small u a) :
    Small u (fun x => Build.code (Q (r x)) (slotAt (f x) (i x) (j x)) (a x)) := by
  have c := h.columns.via r hw
  have a0 := Small.bit (less hi c)
  have a1 := Small.bit (eqNat hj (Len.const 0))
  have a2 := Small.bit (eqNat hi hj)
  have a3 := Small.bit (jobTest h hw (t:=fun x => VertexDecision.Array.Task.unit (i x))
    ((Fast.const [false,false,false]).cat (hi.pair (Len.const 0))))
  have a4 := Small.bit (jobTest h hw (t:=fun x => VertexDecision.Array.Task.sum (i x) (j x))
    ((Fast.const [false,true,false]).cat (hi.pair hj)))
  have a5 := Small.bit (jobTest h hw (t:=fun x => VertexDecision.Array.Task.diagonal (i x) (j x))
    ((Fast.const [false,false,true]).cat (hi.pair hj)))
  have a6 := Small.bit (jobTest h hw (t:=fun x => VertexDecision.Array.Task.bar (i x) (j x) true)
    ((Fast.const [true,false,true]).cat (hi.pair hj)))
  have a7 := Small.bit (jobTest h hw (t:=fun x => VertexDecision.Array.Task.bar (i x) (j x) false)
    ((Fast.const [true,false,false]).cat (hi.pair hj)))
  have p : Small u (fun x => flags (Q (r x)) (f x) (a x) (i x) (j x)) :=
    hf.prod (ha.prod (a0.prod (a1.prod (a2.prod (a3.prod (a4.prod (a5.prod (a6.prod a7))))))))
  exact (p.map press).change fun x => press_ok _ _ _ _ _

def mask : Fin 6 × Bool × Bool × Bool → Bool
  | (0,t,_,_) => t
  | (1,_,z,_) => z
  | (5,_,z,p) => p && z
  | (_,t,z,_) => t && z

theorem mask_ok (L : ℕ) (f : Fin 6) (i j : Fin (L+1)) :
    mask (f,decide (i.val<L),decide (j.val<L),decide (i.val+1<L)) = true ↔
    (slotAt f i.val j.val).used L := by
  have u : i.val ≤ L := Nat.le_of_lt_succ i.isLt
  have v : j.val ≤ L := Nat.le_of_lt_succ j.isLt
  fin_cases f <;> simp [mask,slotAt,Slot.used,u,v]

end
end VertexMachine.Board

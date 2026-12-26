import VertexDecision.UniversalPrinterNames
import VertexMachine.PrintChoice

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board
open VertexDecision.Scan

namespace VertexDecision.Universal.Printer
open VertexDecision.Universal.Lattice Lattice.Time Trace Trace.Build Wire
open VertexDecision.Array (Equation)
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {hu : ∀ x, 0 < u x} {i j n m : A → ℕ} {x y : A → XY}
  {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

theorem pointEq (p : Point w x) (q : Point w y) : Bit w fun i => decide (x i = y i) := by
  apply (band (p.fst.eq q.fst) (p.snd.eq q.snd)).change
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [Print.ratInj.eq_iff,Prod.ext_iff]

section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)}

theorem support_eq (u : ℤ) (hu : 0 < u) (s t : Site Q) :
    support u hu t = Wire.tile u hu s ↔ ∃ e, up t e = s := by
  unfold support
  by_cases e : t.2.val = 0
  · simp [e,Wire.tile]
  simp [e,Wire.tile]

def joins (u : ℤ) (hu : 0 < u) (s : Site Q) (a : Pt) (t : Site Q) :=
  decide (frameName (support u hu t) = frameName (Wire.tile u hu s)) && decide (a = loc t)

def leaves (u : ℤ) (hu : 0 < u) (s : Site Q) (a : Pt) (l : LeadsOf u hu Q) :=
  decide (siteCode (mouth l) = siteCode s) && decide (a = endAt l)

theorem uses_eq (u : ℤ) (hu : 0 < u) (s : Site Q) (a : Pt) :
    (decide (a = fromAt s) || ((sites Q).data.any (joins u hu s a) ||
      (leadList u hu Q).data.any (leaves u hu s a))) = decide (uses u hu s a) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,(sites Q).all,
    (leadList u hu Q).all,true_and,joins,leaves,Bool.and_eq_true,frameInj.eq_iff,
    siteInj.eq_iff,support_eq,exists_and_right,uses]

end

variable {s : ∀ i, Site (Q i)}

theorem usesT (hu : ∀ i, 0 < u i) (p : Fast w fun i => siteCode (s i)) (a : Point w x)
    (b : Given w (fun i => sites (Q i)) (fun _ => siteCode))
    (c : Given w (fun i => leadList (u i) (hu i) (Q i)) (fun _ => leadName)) :
    Small w fun i => decide (uses (u i) (hu i) (s i) (x i)) := by
  have lefts := Rows.any b (d:=fun i => joins (u i) (hu i) (s i) (x i))
    (fun j t e h => band ((supportT (fun k => hu (j k)) h).eq ((tileNameT hu p).via j e))
      (pointEq (a.via j e) (locT h)))
  have rights := Rows.any c (d:=fun i => leaves (u i) (hu i) (s i) (x i))
    (fun j l e h => band ((mouthT h).eq (p.via j e)) (pointEq (a.via j e) (endT h)))
  exact (Small.bit (bor (pointEq a (fromT p)) (bor lefts rights))).change fun i => uses_eq _ _ _ _

theorem siteTileT (hu : ∀ i, 0 < u i) (h : Zval w u) (p : Fast w fun i => siteCode (s i))
    (b : Given w (fun i => sites (Q i)) (fun _ => siteCode))
    (c : Given w (fun i => leadList (u i) (hu i) (Q i)) (fun _ => leadName)) :
    Fast w fun i => points (parts (u i) (hu i) (.inl (s i,true))) :=
  tileT (f:=fun i => uses (u i) (hu i) (s i)) h (locT p)
    (fun y => usesT hu p ((locT p).add (Point.const y)) b c)

end
end VertexDecision.Universal.Printer

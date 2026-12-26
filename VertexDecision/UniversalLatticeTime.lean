import VertexDecision.UniversalLatticeCover
import VertexDecision.UniversalRunMachine

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun

namespace VertexDecision.Universal.Lattice.Time
open Trace Trace.Build
open VertexMachine.Board (Small)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u a b : A → ℤ}
  {i j : A → ℕ} {x y : A → XY}

structure Point (w : A → Word) (p : A → XY) : Prop where
  fst : Zval w fun x => (p x).1
  snd : Zval w fun x => (p x).2

theorem Point.emit (h : Point w x) : Fast w fun i => pointCode (x i) :=
  (emitInt h.fst).pair (emitInt h.snd)

theorem Point.via (h : Point w x) (t : B → A) (e : Fast v fun i => w (t i)) :
    Point v fun i => x (t i) := ⟨h.fst.via t e,h.snd.via t e⟩

theorem fixed (z : ℤ) : Zval w fun _ => z := Fast.const _

theorem fromNat (h : BNat w i) : Zval w fun x => (i x : ℤ) :=
  h.change fun x => by simp

theorem plus (h : Zval w a) (e : Zval w b) : Zval w fun x => a x + b x :=
  (addQ h e).change fun x => by simp

theorem minus (h : Zval w a) (e : Zval w b) : Zval w fun x => a x - b x :=
  (subQ h e).change fun x => by simp

theorem times (h : Zval w a) (e : Zval w b) : Zval w fun x => a x * b x :=
  (mulQ h e).change fun x => by simp

theorem power (h : Zval w a) (k : ℕ) : Zval w fun x => a x ^ k :=
  (Param.powQ h k).change fun _ => by simp

theorem Point.add (h : Point w x) (k : Point w y) : Point w fun i => x i + y i :=
  ⟨plus h.fst k.fst,plus h.snd k.snd⟩

theorem Point.sub (h : Point w x) (k : Point w y) : Point w fun i => x i - y i :=
  ⟨minus h.fst k.fst,minus h.snd k.snd⟩

theorem Point.const (p : XY) : Point w fun _ => p := ⟨fixed _,fixed _⟩

theorem Point.scale (h : Point w x) (k : Zval w a) :
    Point w fun i => along (a i) (x i) := ⟨times k h.fst,times k h.snd⟩

theorem Point.change (h : Point w x) (k : ∀ z, x z = y z) : Point w y :=
  (show x = y from funext k) ▸ h

theorem Point.table {f : A → XY} (h : Small w f) : Point w f :=
  ⟨h.post (fun p => ratWord (p.1 : ℚ)), h.post (fun p => ratWord (p.2 : ℚ))⟩

theorem factorT (h : Zval w u) : Zval w fun i => factor (u i) :=
  times (fixed 10000000) (times (fixed 2000000000000) (power h 4))

theorem fortiethsT (h : Zval w u) (a : ℤ) : Zval w fun i => fortieths (u i) a :=
  times (fixed (500000000000000000*a)) (power h 4)

theorem squareT (h : Zval w u) : Zval w fun i => square (u i) :=
  times (fixed 20000000000000000000) (power h 2)

theorem halfRateT (h : Zval w u) : Zval w fun i => halfRate (u i) :=
  times (fixed 10000000000000000000) (power h 3)

def start (f : Fin 6) (z : Fin 8) := along 2 (Trace.anchor ((slotAt f 0 0).bring (Rail.a z)))

theorem focus_linear (u : ℤ) (f : Fin 6) (i j : ℕ) (z : Fin 8) :
    focus u (slotAt f i j) z =
    along (factor u) (start f z + ((40960*i,40960*j):XY)) := by
  unfold focus grid
  congr 1
  fin_cases f <;> ext <;>
    simp [along,start,Trace.anchor,slotAt,Slot.bring,Slot.swap,Slot.origin,Slot.bay,Bay.center,
      Bay.addr] <;> ring

variable {f : A → Fin 6} {z : A → Fin 8} {t : A → Build.Test}

theorem focusT (h : Zval w u) (g : Small w f) (r : BNat w i) (s : BNat w j) (k : Small w z) :
    Point w fun x => focus (u x) (slotAt (f x) (i x) (j x)) (z x) := by
  have m := Point.table ((g.prod k).map (fun d => start d.1 d.2))
  have p : Point w fun x => (40960*(i x:ℤ),40960*(j x:ℤ)) :=
    ⟨times (fixed 40960) (fromNat r),times (fixed 40960) (fromNat s)⟩
  exact ((m.add p).scale (factorT h)).change fun x => (focus_linear _ _ _ _ _).symm

theorem tipT (h : Zval w u) (g : Small w f) (r : BNat w i) (s : BNat w j) :
    Point w fun x => firstTip (u x) (slotAt (f x) (i x) (j x)) :=
  (focusT h g r s (Small.const 3)).add
    (show Point w (fun x => (0,square (u x))) from ⟨fixed 0,squareT h⟩)

end
end VertexDecision.Universal.Lattice.Time

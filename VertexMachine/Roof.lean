import VertexMachine.Header
import VertexMachine.Paint
import VertexMachine.Recipe

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open VertexDecision Scan Cap Cap.Patch Cap.Patch.Select Cap.Plates

namespace VertexMachine.Param
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option linter.unusedSectionVars false

variable {A : Type} {w : A → Word}
variable {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
    {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
    {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
    {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}

namespace PinsTime

variable {C M : ∀ i, R i → Tilt.P2} {F : ∀ i, U i → Tilt.P2} {n b : A → ℕ}
variable (s : PinsTime w pU pK e a r k)
include s

local notation "sel" => fun x => marks (a x) (r x) (k x)
local notation "po" => fun x => Print.ord (a x) (sel x) (e x)
local notation "co" => fun x => Print.core (a x) (sel x) (e x)
local notation "ol" => fun x => Scan.outline (a x) (order (k x)) (order_all (k x)) (r x)

theorem roofBase (mm : Maps w e (fun _ => xy) M) (fm : Maps w pU (fun _ => xy) F)
    {z : A → ℚ} (d : Qval w z) :
    Paint.Lookup w (fun x => Print.bottom (a x) (e x))
      (fun x i => Print.xyz (Tilt.compress (z x)
        (projection (a x) (order (k x)) (M x) (F x) (z x) i.val))) := by
  intro B u j i hw hi
  exact Print.toCode (compressT (d.via j hw)
    ((s.via j hw).projectT (mm.via j hw) (fm.via j hw)
      (x:=fun x => (i x).val) hi (d.via j hw)))

theorem paintedRoofT (n1 : Len w n) (b1 : Len w b)
    (cm : Maps w e (fun _ => xy) C) (mm : Maps w e (fun _ => xy) M)
    (fm : Maps w pU (fun _ => xy) F) :
    Maps w po (fun _ => Print.bit)
      (fun i => (roof (a i) (r i) (k i) (C i) (M i) (F i) (n i) (b i) (sel i)).order) ∧
    Maps w co (fun _ => Print.xyz)
      (fun i => (roof (a i) (r i) (k i) (C i) (M i) (F i) (n i) (b i) (sel i)).pos) := by
  have head := s.headT (M:=M) (F:=F) n1 b1 cm
  have N := s.stepsT n1 b1
  have low := s.lowT mm fm N head.H
  have q := s.recipeT low
  have m := Param.fixedT n1 b1
  have prec := precT m b1
  have δ := sampleT prec 3
  have h := s.headerT mm fm N head.H head.rad (constant 0)
    (sampleT prec 0) (sampleT prec 1) (constant 0) (constant 0)
  have h' := s.headerT mm fm N head.H head.rad δ
    (sampleT prec 0) (sampleT prec 1) (scaleT δ) (sampleT prec 4)
  have out := Paint.paintT (fix:=fun x => (ol x).fixed (sel x))
    m h h' (s.roofBase mm fm δ) (sampleT prec 2) s.fixedT s.checkT q (Rows.size s.checkT)
  exact ⟨⟨fun j i t z => out.1 j i t z⟩, ⟨fun j i t z => out.2 j i t z⟩⟩

end PinsTime

end
end VertexMachine.Param

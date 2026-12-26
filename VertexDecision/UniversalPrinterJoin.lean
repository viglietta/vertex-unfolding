import VertexDecision.UniversalPrinterParts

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

section
variable {F G : Type} [Fintype F] [Fintype G]

def together (a : List F) (b : List G) : List (F ⊕ G) :=
  a.map Sum.inl ++ b.map Sum.inr

theorem togetherPerm (a : List F) (b : List G) (ha : a.Perm (faces F))
    (hb : b.Perm (faces G)) : (together a b).Perm (faces (F ⊕ G)) := by
  have x : a.Nodup := ha.symm.nodup (Finset.nodup_toList _)
  have y : b.Nodup := hb.symm.nodup (Finset.nodup_toList _)
  have z : (together a b).Nodup := by
    refine List.Nodup.append (x.map Sum.inl_injective) (y.map Sum.inr_injective) ?_
    rintro (_|_) <;> simp
  apply (List.perm_ext_iff_of_nodup z (Finset.nodup_toList _)).mpr
  rintro (v|v)
  · simp [together,ha.mem_iff,faces]
  simp [together,hb.mem_iff,faces]

end

section
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

abbrev Combined (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  Frame u hu Q ⊕ Lattice.Parts Q

def name : Combined u hu Q → Word := sum frameName partName

def finalPins (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  (leadList u hu Q).unique.map (route u hu Q).pin

def order (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    PrintOrder (route u hu Q).board where
  name := name
  inj := sum_inj frameInj partInj
  ids := together (frameOrder u hu Q).ids (sortedParts u hu Q).ids
  complete := togetherPerm _ _ (frameOrder u hu Q).complete (sortedParts u hu Q).complete
  pins := ((frameOrder u hu Q).pins.map (Pin.map Sum.inl) ++
      (sortedParts u hu Q).pins.map (Pin.map Sum.inr)) ++ finalPins u hu Q
  pin_eq := List.Perm.append (List.Perm.append ((frameOrder u hu Q).pin_eq.map _)
    ((sortedParts u hu Q).pin_eq.map _)) ((fullPerm (leadList u hu Q)).map _)
  welds := ((frameOrder u hu Q).welds.map (Prod.map Sum.inl Sum.inl) ++
      (sortedParts u hu Q).welds.map (Prod.map Sum.inr Sum.inr)) ++ (finalPins u hu Q).map ends
  weld_eq := by
    apply List.Perm.append (List.Perm.append ((frameOrder u hu Q).weld_eq.map _)
      ((sortedParts u hu Q).weld_eq.map _))
    rw [finalPins,List.map_map]
    exact (fullPerm (leadList u hu Q)).map _

end

theorem lastPinT (hu : ∀ i, 0 < u i) (h : Zval w u)
    {l : ∀ i, LeadsOf (u i) (hu i) (Q i)} (e : Fast w fun i => leadName (l i)) :
    Fast w fun i => pinWord name ((route (u i) (hu i) (Q i)).pin (l i)) := by
  have a : Fast w fun i => tapName (l i).1 := left e
  have b := right (right (right (blockT hu h a)))
  have t : Fast w fun i => Time.label (endpiece (l i)).2 := by
    apply bySum (i:=fun i => (l i).2) (c:=fun _ => VertexMachine.key) (d:=fun _ => VertexMachine.key)
      (f:=fun i r => Time.label (endpiece (Q:=Q i) (hu:=hu i) ⟨(l i).1,r⟩).2) (right e)
    · intro B v j r d q
      have k : Rows w (fun i => (blockAt (u i) (hu i) (l i).1).first) (fun _ => Time.label) := left b
      exact Rows.pick (Rows.via k j d) r q
    intro B v j r d q
    have k : Rows w (fun i => (blockAt (u i) (hu i) (l i).1).last) (fun _ => Time.label) := right b
    exact Rows.pick (Rows.via k j d) r q
  have point := (postT h (endT e) (locT (mouthT e))).emit
  exact (((Fast.const [false]).cat (tailNameT e)).pair
    ((Fast.const [true]).cat (a.pair t))).pair (point.pair point)

theorem finalPinsT (z : EquationTime w Q) (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Rows w (fun i => finalPins (u i) (hu i) (Q i)) (fun _ => pinWord name) :=
  Rows.map (f:=fun i => (route (u i) (hu i) (Q i)).pin)
    (listOnce (leadsT z hu) (fun _ => leadInj))
    (fun j _ e p => lastPinT (fun k => hu (j k)) (h.via j e) p)

end
end VertexDecision.Universal.Printer

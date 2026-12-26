import VertexDecision.UniversalPrinterPath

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
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

def activeList (Q : Fin m → Equation (Fin n)) : Listing (Address Q) :=
  (taps Q).filter (fun t => t.left = true)

def leadList (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Listing (LeadsOf u hu Q) :=
  (activeList Q).sigma fun p =>
    (Listing.fin (blockAt u hu p).first.length).sum (Listing.fin (blockAt u hu p).last.length)

def tapName (p : Address Q) := tapCode p.val

def leadName : LeadsOf u hu Q → Word :=
  sigma tapName fun _ => sum VertexMachine.key VertexMachine.key

theorem leadInj : Function.Injective (leadName (Q:=Q) (hu:=hu)) :=
  sigma_inj (subtype_inj tap_inj) (fun _ => sum_inj key_inj key_inj)

def howMany (d : Device) := if d = .hinge then 2 else 1

theorem sizes (u : ℤ) (hu : 0 < u) (p : Address Q) :
    let b := blockAt u hu p
    howMany p.val.dev = b.first.length ∧ howMany p.val.dev = b.last.length := by
  unfold blockAt
  cases p.val.dev <;> exact ⟨rfl,rfl⟩

end

theorem activeT (z : EquationTime w Q) :
    Given w (fun i => activeList (Q i)) (fun _ => tapName) := by
  apply givenFilter (P:=fun _ t => t.left = true) (tapList z)
  intro B v j t hw ht
  exact ((leftSmall ht).post (fun b => [b])).change fun i => by simp

theorem leadsT (z : EquationTime w Q) (hu : ∀ i, 0 < u i) :
    Given w (fun i => leadList (u i) (hu i) (Q i)) (fun _ => leadName) := by
  apply Given.sigmaRows (ts:=fun i p =>
    (Listing.fin (blockAt (u i) (hu i) p).first.length).sum
      (Listing.fin (blockAt (u i) (hu i) p).last.length)) (activeT z)
  intro B v j t hw ht
  have b := (devSmall (p:=fun i => (t i).val) ht).post (fun d => rep (howMany d))
  exact Given.alt (VertexMachine.Board.finite
      (b.change fun i => congrArg rep (sizes _ (hu (j i)) (t i)).1))
    (VertexMachine.Board.finite (b.change fun i => congrArg rep (sizes _ (hu (j i)) (t i)).2))

variable {l : ∀ i, LeadsOf (u i) (hu i) (Q i)}

theorem onTapT (h : Fast w fun i => leadName (l i)) :
    Fast w fun i => tapCode (onTap (l i)) := by
  have q : Fast w fun i => tapCode (l i).1.val := left h
  apply (((right h).sign).branch (peerT q) q).change
  intro i
  dsimp only [leadName,sigma,onTap]
  cases (l i).2 <;> rfl

theorem keyT (h : Fast w fun i => leadName (l i)) :
    Small w fun i => Wire.key (l i) := by
  let num (i : A) := Sum.elim Fin.val Fin.val (l i).2
  have a : Len w num := (right h).tail.change fun i => by
    dsimp only [leadName,sigma,num]
    cases (l i).2 <;> rfl
  exact (Small.bit (eqNat a (Len.const 1))).change fun i => by
    dsimp only [Wire.key,num]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    cases (l i).2 <;> simp

theorem mouthT (h : Fast w fun i => leadName (l i)) :
    Fast w fun i => siteCode (mouth (l i)) :=
  (onTapT h).pair (((devSmall (onTapT h)).prod (keyT h)).post fun v =>
    rep (Wire.last v.1.kind v.2).val)

theorem endT (h : Fast w fun i => leadName (l i)) :
    Point w fun i => endAt (l i) :=
  portT (onTapT h) (((devSmall (onTapT h)).prod (keyT h)).map fun z => goal z.1.kind z.2)

end
end VertexDecision.Universal.Printer

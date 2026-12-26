import VertexMachine.PrintRows
import VertexMachine.BoardBond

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

theorem Small.injection {D : Type} [Fintype D] {f : A → D} {c : D → Word}
    (hc : Function.Injective c) (p : Fast w (fun x => c (f x))) : Small w f := by
  classical
  intro g h
  suffices ∀ l : List D, ∃ z, Fast w z ∧ ∀ x, f x ∈ l → z x = g (f x) x by
    obtain ⟨z,hz,e⟩ := this Finset.univ.toList
    exact hz.change fun x => e x (by simp)
  intro l
  induction l with
  | nil => exact ⟨_, Fast.const [], by simp⟩
  | cons a l ih =>
    obtain ⟨z,hz,e⟩ := ih
    refine ⟨_, (p.eq (Fast.const (c a))).branch (h a) hz, fun x hx => ?_⟩
    by_cases H : f x = a
    · simp [H]
    · simp [hc.eq_iff,H,e x (by simpa [H] using hx)]

attribute [local instance] Library.lab Library.test Library.rods

abbrev BitBranch := Σ r : RodKind, Σ l : Bool, Branch r l

def brEnc : BitBranch → Word :=
  sigma Source.field fun _ => sigma (fun l => [l]) fun _ => sum key key

theorem field_inj {D : Type} [Fintype D] : Function.Injective (@Source.field D _) :=
  fun _ _ h => (Fintype.equivFin D).injective (key_inj h)

theorem br_inj : Function.Injective brEnc :=
  sigma_inj field_inj (fun _ => sigma_inj bool_inj (fun _ => sum_inj key_inj key_inj))

variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

def twigKind {m n : ℕ} {Q : Fin m → Equation (Fin n)} (t : Twigs Q) : BitBranch :=
  ⟨t.1.kind,t.1.left,t.2⟩

theorem brRead {t : ∀ x, Twigs (Q x)} (p : Fast w (fun x => twigCode (t x))) :
    Small w (fun x => twigKind (t x)) := by
  have h : Fast w (fun x => tapCode (t x).1) := left p
  have d := (devSmall h).post (fun z => Source.field z.kind)
  have b := (leftSmall h).post (fun z => [z])
  exact Small.injection br_inj (d.pair (b.pair (right p)))

theorem codedRead (h : EquationTime w Q) {r : B → A} (hw : Fast u (fun x => w (r x)))
    {g : ∀ x, Main (Q (r x))} (p : Fast u (fun x => mainCode (g x))) :
    Small u (fun x => coded (Q (r x)) (g x)) := by
  apply fieldSmall
  apply bySum (i:=g) (c:=fun _ => gridCode) (d:=fun _ => twigCode)
    (f:=fun x i => Source.field (coded (Q (r x)) i)) p
  · intro C y j v hz hv
    have b := nodeRead (b:=fun x => (v x).1) (left hv)
    have k := rel_small (b:=fun x => (v x).2) (right hv)
    have f (e : Pole) := smallEdge h (r:=fun x => r (j x)) (hw.via j hz)
      (a:=fun x => padAt (v x)) b k e
    exact ((f .bottom).prod ((f .right).prod ((f .top).prod (f .left)))).post
      (fun z => Source.field (Sum.inl z : Library.Idx))
  · intro C y j v _ hv
    have f := (devSmall (p:=fun x => (v x).1) (left hv)).prod (brRead hv)
    exact f.post fun z => Source.field (Sum.inr (z.1.test,z.1.long,z.2) : Library.Idx)

end
end VertexMachine.Board

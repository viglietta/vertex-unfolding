import VertexDecision.Hubs

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare

variable {V T P : Type} (L : Outline V T P) (special : P) (low : V → V2)

def shift (a b : V2) (t : ℝ) := a + t • (b-a)

def slotRoute (w : Option P) (t : ℝ) :=
  shift (L.atLow low (L.wall w)) (L.atLow low (turn (L.wall w))) t

structure SlotTest (mouth : Bool → P → Bool → V2) (t : Bool → P → Bool → ℝ) : Prop where
  place : ∀ b p i, mouth b p i = L.slotRoute low (host special b p) (t b p i)
  start : ∀ b p, 0 < t b p false
  length : ∀ b p, t b p false < t b p true
  finish : ∀ b p, t b p true < 1
  gap : ∀ p, p ≠ special → t false p true < t true p false

end VertexDecision.Cap.Outline

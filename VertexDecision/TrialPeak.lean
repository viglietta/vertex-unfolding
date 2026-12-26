import VertexDecision.TrialWidth
import VertexDecision.TrialInput

namespace VertexDecision.DiskSection.Alg
open Flare

variable {A B D E F : Type} [DecidableEq D] [DecidableEq E]

theorem tower_sized (k : ℕ) : Sized 0 (tower k) := by
  induction k with
  | zero => exact Sized.one
  | succ k ih => exact ih.mul (by simpa using Sized.nat (n:=0) 2 (by decide))

theorem picked_small {n : ℕ} {rows : Rows} (h : ∀ r ∈ rows, ∀ x ∈ r, SmallRat3 n (embed x))
    (a b : P) : ∀ x ∈ pickRow rows a b, SmallRat3 n (embed x) := by
  unfold pickRow choose
  cases e : rows.find? (fun xs => decide (a ∈ xs ∧ b ∈ xs)) with
  | none => simp
  | some r => exact h r (List.mem_of_find?_eq_some e)

def triPeak (x : T) := max x.1.peak (max x.2.1.peak x.2.2.peak)

namespace Printer
variable (a : Printer D E)

def limit := armBits a.bits + (a.net.nodes.length+30)*a.net.nodes.length

def PeakBound : Prop :=
  ∀ d, let z := a.frames d
    let t := a.height d
    let m := 2^(703*(a.limit+16))
    (tower (a.exponent d)).peak ≤ m ∧
    ∀ (i : Index) (j : Fin 4) (k : Fin 29),
      triPeak (z.panel j i z.t) ≤ m ∧ triPeak (z.top j k t) ≤ m ∧
      (z.panelEval j k t i).peak ≤ m ∧
      (detect (z.origin i) (z.origin (next i)) (z.sideRows a.rows i)
        (z.panel j i 1)).peak ≤ m ∧
      ∀ x ∈ z.sideRows a.rows i,
        (orient (z.origin i) (z.origin (next i)) (read x)).peak ≤ m

theorem peak_bound (h : a.net.Complete) (p : ∀ d, (a.frames d).DataBits a.bits)
    (w : ∀ r ∈ a.rows, ∀ x ∈ r, SmallRat3 a.bits (embed x)) : a.PeakBound := by
  intro d
  dsimp only
  have l : a.exponent d ≤ a.limit := Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (h.limit d)) _
  have q : a.bits ≤ a.limit := by unfold limit armBits; omega
  have t : Sized a.limit (Q.read (a.height d)) := by
    apply Sized.leaf
    rw [height,tower_val]
    exact (SmallRat.two.pow _).mono (by simpa using l)
  have v := (p d).mono q
  constructor
  · apply (tower_sized _).peak.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [tower_cost]; omega
  intro i j k
  have xs : ∀ x ∈ (a.frames d).sideRows a.rows i, SmallRat3 a.limit (embed x) :=
    fun x e => (picked_small w _ _ x e).mono q
  refine ⟨(v.panel j i (Sized.leaf v.t)).peak (by rw [Frame.panel_cost]; decide),
    (v.top j k t).peak (by rw [Frame.top_cost]; decide),?_,?_,?_⟩
  · simpa only [Frame.test_cost] using (v.test j k i t).peak
  · exact (v.wall j i xs).peak.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ ((Frame.wall_cost _ _ _ _).trans (by decide))))
  · intro x e
    exact ((v.origin i).orient (v.origin (next i)) (Sized3.leaf (xs x e))).peak.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide : 15 ≤ 703)))

end Printer

theorem Data.peak_bound (b : Data A B D E F) (h : b.net.Complete)
    (u : ∀ x, SmallRat3 b.bits (embed (b.pos x))) (scale : SmallRat b.bits b.m)
    (many : SmallRat b.bits b.q) (t : SmallRat b.bits b.t) (r : ∀ d, SmallRat b.bits (b.rank d)) :
    b.printer.PeakBound := by
  refine b.printer.peak_bound h (fun d => ⟨fun _ => u _,scale,many,t,r d⟩) ?_
  intro xs w x e
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp w
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp e
  exact u v

end VertexDecision.DiskSection.Alg

import VertexMachine.PrintSerialize
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod Small)
open Param (constant)
namespace Print
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {s t : ∀ x, Finset (X x)}

def Family (w : A → Word) {X : A → Type} (s : ∀ x, Finset (X x)) (c : ∀ x, X x → Word) :=
  ∃ l : ∀ x, List (X x), Rows w l c ∧ ∀ x i, i ∈ l x ↔ i ∈ s x

namespace Family

theorem via (h : Family w s c) (j : B → A) (p : Fast u fun x => w (j x)) :
    Family u (fun x => s (j x)) (fun x => c (j x)) := by
  obtain ⟨l,z,e⟩ := h
  exact ⟨_,Rows.via z j p,fun x => e (j x)⟩

theorem image [∀ x, DecidableEq (Y x)] (h : Family w s c) {f : ∀ x, X x → Y x}
    (p : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ y, X (j y)),
      Fast u (fun y => w (j y)) → Fast u (fun y => c (j y) (i y)) →
      Fast u (fun y => d (j y) (f (j y) (i y)))) :
    Family w (fun x => (s x).image (f x)) d := by
  obtain ⟨l,z,e⟩ := h
  exact ⟨_,Rows.map (f:=f) z p,fun _ _ => by simp [e]⟩

theorem filter (h : Family w s c) {p : ∀ x, X x → Prop} [∀ x, DecidablePred (p x)]
    (q : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ y, X (j y)),
      Fast u (fun y => w (j y)) → Fast u (fun y => c (j y) (i y)) →
      Bit u (fun y => decide (p (j y) (i y)))) :
    Family w (fun x => (s x).filter (p x)) c := by
  obtain ⟨l,z,e⟩ := h
  exact ⟨_,Rows.filter (d:=fun x i => decide (p x i)) z q,fun _ _ => by simp [e]⟩

theorem join [∀ x, DecidableEq (X x)] (h : Family w s c) (k : Family w t c) :
    Family w (fun x => s x ∪ t x) c := by
  obtain ⟨l,z,e⟩ := h
  obtain ⟨m,y,f⟩ := k
  exact ⟨_,Source.append z y,fun _ _ => by simp [e,f]⟩

theorem add [∀ x, DecidableEq (X x)] (h : Family w s c) {v : ∀ x, X x}
    (q : Fast w (fun x => c x (v x))) : Family w (fun x => insert (v x) (s x)) c := by
  obtain ⟨l,z,e⟩ := h
  exact ⟨_,Source.push q z,fun _ _ => by simp [e]⟩

theorem card [∀ x, DecidableEq (X x)] (h : Family w s c)
    (inj : ∀ x, Function.Injective (c x)) : Len w (fun x => (s x).card) := by
  obtain ⟨l,z,e⟩ := h
  refine changeNat (Rows.size (Rows.dedup z inj)) fun x => ?_
  have eq : (l x).dedup.toFinset = s x := by ext; simp [e]
  rw [← eq,List.toFinset_card_of_nodup (List.nodup_dedup _)]

theorem every [∀ x, Fintype (X x)] (h : Family w (fun x => @Finset.univ (X x) _) c)
    {p : ∀ x, X x → Prop} [∀ x, DecidablePred (p x)]
    (q : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ y, X (j y)),
      Fast u (fun y => w (j y)) → Fast u (fun y => c (j y) (i y)) →
      Bit u (fun y => decide (p (j y) (i y)))) :
    Bit w (fun x => decide (∀ i, p x i)) := by
  obtain ⟨l,z,e⟩ := h
  have a := Rows.any z (d:=fun x i => !decide (p x i)) (fun j i u v => bneg (q j i u v))
  refine (bneg a).change fun x => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [e]

def least (s : Finset ℚ) (d : ℚ) := if h : s.Nonempty then s.min' h else d

theorem minimum {s : A → Finset ℚ} {v : A → ℚ}
    (h : Family w s (fun _ => ratWord)) (p : Qval w v) :
    Qval w (fun x => least (s x) (v x)) := by
  obtain ⟨l,z,e⟩ := h
  let ok (x : A) (i : ℚ) := !((l x).any fun j => decide (j < i))
  have a := chooseCode (z:=v) z p (p:=ok) (fun j i u t =>
    bneg (Rows.any (Rows.via z j u) (d:=fun x y => decide (y < i x))
      (fun k _ r g => Param.less g (t.via k r))))
  refine a.change fun x => ?_
  apply congrArg ratWord
  unfold Alg.choose least
  dsimp only
  have law (i : ℚ) : ok x i = true ↔ ∀ j ∈ s x, i ≤ j := by simp [ok,e]
  split
  · rename_i b
    have mem := Finset.min'_mem (s x) b
    have best : ok x ((s x).min' b) = true :=
      (law _).mpr (fun _ t => Finset.min'_le _ _ t)
    cases q : (l x).find? (ok x) with
    | none => exact (List.find?_eq_none.mp q _ ((e _ _).mpr mem) best).elim
    | some i =>
      exact le_antisymm ((law _).mp (List.find?_some q) _ mem)
        (Finset.min'_le _ _ ((e _ _).mp (List.mem_of_find?_eq_some q)))
  · rename_i b
    cases q : (l x).find? (ok x) with
    | none => rfl
    | some i => exact (b ⟨i,(e _ _).mp (List.mem_of_find?_eq_some q)⟩).elim

theorem samples {s : A → Finset ℚ} (h : Family w s (fun _ => ratWord)) :
    Family w (fun x => Angle.samples (s x)) (fun _ => ratWord) := by
  apply h.join
  apply h.image
  intro B u j i p q
  have z := (h.via j p).filter (p:=fun x y => i x < y)
    (fun k _ e t => Param.less (q.via k e) t)
  exact divQ (addQ q (z.minimum q)) (constant 2)
end Family
end Print

end
end VertexMachine

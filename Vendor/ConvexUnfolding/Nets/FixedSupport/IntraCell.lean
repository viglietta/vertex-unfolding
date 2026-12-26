module

public import ConvexUnfolding.Nets.FixedSupport.FixedSupportAssembly

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Restricted row checker for the intra-cell (m = 0) family

`cellRows G vt ft is js` checks, for every facet index `i ∈ is` (label triple
`ft[i]`), the rows against the labels `j ∈ js` not on the facet. This is the
same per-row kernel checker `rowCheck`, applied only to the pairs of one coarse
cell. `cellRows_sound` gives `RowPos` for those pairs, which feeds
`fixed_support_of_rows`. Nothing is claimed about pairs outside `js`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.HistoryPlan
open Cert

def labelRows (G : CGlob) (vt : List VRec) (fp : FPre) (t : Labels) : List Nat → Bool
  | [] => true
  | j::js => ((Nat.beq j t.1 || Nat.beq j t.2.1 || Nat.beq j t.2.2) ||
      (match vt[j]? with
       | some v => rowCheck G fp v
       | none => false)) && labelRows G vt fp t js

def facetCellOK (G : CGlob) (vt : List VRec) (ft : List Labels) (js : List Nat) (i : Nat) : Bool :=
  match ft[i]? with
  | none => false
  | some t =>
    match vt[t.1]?,vt[t.2.1]?,vt[t.2.2]? with
    | some a,some b,some c => labelRows G vt (mkPre a b c) t js
    | _,_,_ => false

def cellRows (G : CGlob) (vt : List VRec) (ft : List Labels) (is js : List Nat) : Bool :=
  is.all (facetCellOK G vt ft js)

theorem labelRows_sound (G : CGlob) (vt : List VRec) (fp : FPre) (t : Labels) :
    ∀ js : List Nat, labelRows G vt fp t js=true →
      ∀ j v, j∈js → vt[j]?=some v → j≠t.1 → j≠t.2.1 → j≠t.2.2 → rowCheck G fp v=true
  | [],_,j,_,hj,_,_,_,_ => by simp at hj
  | k::ks,h,j,v,hj,hv,h1,h2,h3 => by
    simp only [labelRows,Bool.and_eq_true,Bool.or_eq_true] at h
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · rcases h.1 with ((e|e)|e)|e
      · exact absurd (Nat.eq_of_beq_eq_true e) h1
      · exact absurd (Nat.eq_of_beq_eq_true e) h2
      · exact absurd (Nat.eq_of_beq_eq_true e) h3
      · rw [hv] at e; exact e
    · exact labelRows_sound G vt fp t ks h.2 j v hj hv h1 h2 h3

theorem cellRows_sound (is js : List Nat) (h : cellRows glob vtab labels14 is js=true)
    (i : Nat) (hi : i∈is) (t : Labels) (ht : labels14[i]?=some t) :
    ∀ va vb vc vj j, vtab[t.1]?=some va → vtab[t.2.1]?=some vb → vtab[t.2.2]?=some vc →
      j∈js → vtab[j]?=some vj → j≠t.1 → j≠t.2.1 → j≠t.2.2 → RowPos glob va vb vc vj := by
  intro va vb vc vj j ha hb hc hjs hj h1 h2 h3
  have hf := List.all_eq_true.mp h i hi
  unfold facetCellOK at hf
  rw [ht] at hf
  simp only [ha,hb,hc] at hf
  exact rowPos_of_check _ _ _ _ (labelRows_sound glob vtab _ t js hf j vj hjs hj h1 h2 h3)

end ConvexUnfolding.SectionH.FixedSupport

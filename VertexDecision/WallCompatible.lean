import VertexDecision.WallReference

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Slice Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
open Flare.Sections (Form)
set_option synthInstance.maxSize 16384

variable {v : Apex A} {T : A.Tile} {sel : Nonroot T → Fin 3}
variable {order : Ordinary A.WallIndex sel → Bool} {C : Cladding A.WallIndex sel}
variable [Fintype K] [Fintype U]
open Separation
variable {hub : Side A.Tile → V2} {N : Bool × A.WallIndex → V2} {Z : ℝ}

variable (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d)
variable (u : A.Upright (X d) (pos d) (δ d) w)
variable (m : D.Attached X pos δ h 0 d v)
variable (s : ∀ j, Small (D.rate j) h 0)
variable (cl : A.Cluster (D.yard X pos h 0 d))
variable (z : Levels v C D.H Z) (deck : A.plan.Decked A.plates.special sel order v C)
variable (o : A.plan.Overlay A.plates.special (D.low X pos d) hub (D.lifted X pos h 0 d) N (δ d) v)
variable (test : ∀ j, A.plan.WallTest A.plates.special sel v j ((D.frame X pos d j).level (δ d)))
local notation "F" => D.frame X pos d
local notation "W" => faceWall order (pos d) v C
local notation "Q" => A.plan.roofFace A.plates.special sel order v C
local notation "J" => joined order (pos d) v C
local notation "P" => assign (pos d) v C
local notation "Y" => D.yard X pos h 0 d
local notation "Lvl" => D.H + h
local notation "Hat" => fun j => Separation.High (D.H+h) (Set.ofPred (W j))
local notation "SideAt" => A.plan.beyondSide A.plates.special (D.low X pos d) (D.lifted X pos h 0 d)
set_option maxHeartbeats 700000

include g k u m s o test

theorem Attached.old_compatible (j : Option A.WallIndex) (e : Old A.Tile A.WallIndex)
    (area : orient (v (.inr (0,e))) (v (.inr (1,e))) (v (.inr (2,e))) ≠ 0)
    (ne : (v (.inr (2,e))).1 ≠ (v (.inr (0,e))).1) :
    Compatible (D.H+h) {x | W j x} (v '' hole (Belt R) e) := by
  by_cases t : ∃ x, Hull (· ∈ Hat j) x ∧ Hull (· ∈ v '' hole (Belt R) e) x
  · obtain ⟨x,f,t'⟩ := t
    obtain ⟨b,p,eq,he⟩ := m.at_old g k u s o test j e f t' area
    have slot (i : Bool) : v (.inr (if i then 2 else 0,e)) = D.post X pos δ h 0 d j b i := by
      rw [he,← eq]
      exact m.post b p i
    have on (i : Bool) : W j (v (.inr (if i then 2 else 0,e))) := by
      rw [slot]
      exact (m.actual _ _).mpr (.inr (.inr (.inr (.inr ⟨b,p,i,eq,rfl⟩))))
    right
    refine ⟨v (.inr (0,e)),v (.inr (2,e)),v (.inr (1,e)),
      realize (δ d) D.H (D.low X pos d (A.plates.mark j)),?_,ne,?_,on false,on true,
      (m.actual _ _).mpr (.inr (.inr (.inl rfl))),.inl ?_⟩
    · ext y
      simp only [Rim,hole,Set.image_insert_eq,Set.image_singleton,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    · have neg : orient (v (.inr (0,e))) (v (.inr (2,e))) (v (.inr (1,e))) =
          -orient (v (.inr (0,e))) (v (.inr (1,e))) (v (.inr (2,e))) := by
        unfold orient
        ring
      rwa [neg,neg_ne_zero]
    · have z : v (.inr (0,e)) = D.post X pos δ h 0 d j b false := slot false
      rw [z]
      change D.H < D.H-(slotPoint b false (D.rate j) h 0).2
      exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (above (s j).rise (s j).weak
        ((s j).inner _ _).1 ((s j).inner _ _).2))
  exact .inl (fun x a b => (t ⟨x,a,b⟩).elim)

theorem Attached.new_compatible (top : ∀ i, (v i).2.2 ≤ D.H+h)
    (j : Option A.WallIndex) (i : Raw A.Tile A.WallIndex) {S : Set V3}
    (high : ∀ x ∈ S, x.2.2 = D.H+h) (a : Patch.Cover v (marks (A.plan.roof A.plates.special i)) S)
    (own : ∀ y ∈ S, Patch.Inner v (marks (A.plan.roof A.plates.special i)) y) :
    Compatible (D.H+h) {x | W j x} S := by
  left
  intro x f b
  have lane := m.at_carrier g k u s o j a (A.plan.roof_carrier _ i) f b
  have zero := in_plane _ (m.zero g k u j) (Hull.mono (fun _ y => y.1) f)
  let l := (F j).level (δ d)
  have strict (y) (hy : y ∈ S) : 0 < l.atPt y := by
    have e := lift_compare l (D.H+h) y
    rw [high y hy,sub_self,mul_zero,add_zero] at e
    rw [e]
    have lbound (t) : l.atPt (v t) ≤ (horizontalAt l (D.H+h)).atPt (v t) := by
      have k := mul_nonpos_of_nonneg_of_nonpos (test j).rise.le (sub_nonpos.mpr (top t))
      rw [lift_compare l (D.H+h)]
      exact add_le_of_nonpos_right k
    apply own y hy (horizontalAt l (D.H+h)) rfl
    · intro a p
      exact ((test j).side lane p).1.trans (lbound _)
    obtain ⟨t,hp,not⟩ := A.plan.inner_corner A.plates.special i
    have side := (test j).side lane hp
    refine ⟨t,hp,(side.1.lt_of_ne ?_).trans_le (lbound _)⟩
    intro eq
    obtain ⟨a,b,k⟩ := A.plan.top_outer A.plates.special sel (side.2 eq.symm)
    exact not ((retain_inj sel k) ▸ b)
  exact ((positive_hull l strict b).ne' zero).elim

end VertexDecision.Cap.Pins.Parameters

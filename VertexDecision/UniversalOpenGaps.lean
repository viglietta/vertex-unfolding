import VertexDecision.UniversalOpenDouble

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn} {f : ℝ → ℕ → Turn}

variable {S T : Set V2} {d d' j' : Bool} {δ : ℝ} {t s : Turn}

def EndZone (L : ℝ) (d : Bool) (S : Set V2) := ∀ z ∈ S, -6 < (side L d z).2

theorem side_square (L : ℝ) (d : Bool) (z : V2) : side L d (side L d z) = z := by
  cases d
  · rfl
  ext <;> simp [side,reflect]

theorem EndZone.separate (big : 40000 ≤ L) (l : EndZone L true S) (r : EndZone L false T) :
    Disjoint (convexHull ℝ S) (convexHull ℝ T) := by
  refine split_line (0,1) (-6) ?_ ?_
  · intro z hz
    have b := l z hz
    change -6 < -5/2*L-z.2 at b
    simp [dot2]
    linarith only [big,b]
  intro z hz
  simp [dot2]
  exact (r _ hz).le

theorem EndZone.away (big : 40000 ≤ L) (l : EndZone L d S) (r : EndZone L d' T)
    (ne : d ≠ d') : Disjoint (convexHull ℝ S) (convexHull ℝ T) := by
  cases d <;> cases d'
  · exact (ne rfl).elim
  · exact (EndZone.separate big r l).symm
  · exact EndZone.separate big l r
  exact (ne rfl).elim

theorem Decorated.zone (h : Decorated m L a) (d j : Bool) (e : i ≤ m+2) :
    EndZone L d (copy m L a d j i) := by
  rintro _ ⟨z,hz,rfl⟩
  rw [side_square]
  exact (h.span _ _ e z hz).2.2.1

theorem Allowed.zone_top (u : Allowed m L a δ) (d : Bool) (h : Roof L T) (near : Retreat.near δ t) :
    EndZone L d (side L d '' t.act '' T) := by
  rintro _ ⟨z,hz,rfl⟩
  rw [side_square]
  exact lt_of_lt_of_le (by norm_num) (h.above u.big near u.small _ hz)

theorem Decorated.horizontal (h : Decorated m L a) (d : Bool) (e : i ≤ m+2) (f : k ≤ m+2) :
    Disjoint (panel m L a d false i) (panel m L a d true k) := by
  have eq (z : V2) : dot2 (1,0) (side L d z) = z.1 := by
    cases d <;> simp [dot2,side,reflect]
  refine split_line (1,0) 0 ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    rw [eq]
    have v : z.1 + 2*L < 3 := (h.span false i e z hz).2.1
    linarith only [h.big,v]
  rintro _ ⟨z,hz,rfl⟩
  rw [eq]
  have v : -z.1 + L < 3 := (h.span true k f z hz).2.1
  linarith only [h.big,v]

theorem Decorated.other_row (h : Decorated m L a) (e : i ≤ m+2) (f : k ≤ m+2)
    (ne : d ≠ d' ∨ j ≠ j') :
    Disjoint (panel m L a d j i) (panel m L a d' j' k) := by
  by_cases g : d = d'
  · subst d'
    have z := ne.resolve_left (not_not.mpr rfl)
    cases j <;> cases j'
    · exact (z rfl).elim
    · exact h.horizontal d e f
    · exact (h.horizontal d f e).symm
    exact (z rfl).elim
  exact EndZone.away h.big (h.zone d j e) (h.zone d' j' f) g

theorem Allowed.docks (u : Allowed m L a δ) (hs : Roof L S) (ht : Roof L T)
    (r : Retreat.near δ s) (q : Retreat.near δ t) (ne : d ≠ d') :
    Disjoint (dock L d s S) (dock L d' t T) :=
  EndZone.away u.big (u.zone_top d hs r) (u.zone_top d' ht q) ne

theorem Allowed.remote (u : Allowed m L a δ) (h : Roof L T) (near : Retreat.near δ t)
    (d d' j : Bool) (hi : i ≤ m+2) :
    Disjoint (panel m L a d j i) (dock L d' t T) := by
  by_cases g : d = d'
  · subst d'
    exact u.below d h near j hi
  exact EndZone.away u.big (u.toDecorated.zone d j hi) (u.zone_top d' h near) g

end VertexDecision.Ten.Opening

import VertexDecision.PortsEnd
import VertexDecision.TagGap

noncomputable section
namespace VertexDecision.Trace
open Flare Lock.Plate VertexDecision.Array
open scoped Classical

variable {L n m : ℕ} {act : Port → Prop} {v w : Node} {a b : Pt} {p q : Port}
    {s k : ℝ} {F W : Bodies} {Q : Fin m → Equation (Fin n)}

def patch (L : ℕ) (act : Port → Prop) (v : Node) (a b : Pt) :=
  (tilesOf L designs v).bond a b ∨
    ∃ p : Port, act p ∧ p.Used L ∧ v = p.owns ∧ a = p.point 46 ∧ b = p.point 45

def adapt (L : ℕ) (act : Port → Prop) (v : Node) (a b : Pt) :=
  marking (decide (even a)) (decide (patch L act v a b))

theorem patch.mask (h : patch L act v a b) : Trace.mask b.1 b.2 := by
  rcases h with e|⟨p,_,_,_,_,rfl⟩
  · exact carrier_mask ((tilesOf L designs v).at_site a b e).2.1
  · exact p.eligible

theorem adapt_mid : AllowedMid (adapt L act v a b) ↔ patch L act v a b := by
  simp only [AllowedMid,adapt,marking]
  split_ifs <;> simp_all [Label.bond,Label.tip]

theorem patch.selected (h : b ∈ carrier L designs v) :
    patch L act v a b ↔ (tilesOf L designs v).bond a b := by
  refine ⟨?_,Or.inl⟩
  rintro (e|⟨p,_,_,_,_,rfl⟩)
  · exact e
  · exact (p.unused (by decide : |(45:ℤ)| < 46) h).elim

theorem adapt.old (h : b ∈ carrier L designs v) :
    adapt L act v a b = (tilesOf L designs v).mark a b := by
  simp only [adapt,Network.mark,patch.selected h]

theorem adapt.new (h : act p) (use : p.Used L) :
    adapt L act p.owns (p.point 46) (p.point 45) = .double := by
  have e : patch L act p.owns (p.point 46) (p.point 45) := .inr ⟨p,h,use,rfl,rfl,rfl⟩
  simp [adapt,marking,e,p.even]

theorem adapt.allowed (act : Port → Prop) (h : a ∈ carrier L designs v) :
    let l := adapt L act v a
    Allowed (l (a.1,a.2-1)) (l (a.1+1,a.2)) (l (a.1,a.2+1)) (l (a.1-1,a.2)) := by
  apply labels (carrier_mask h)
  all_goals intro e; exact patch.mask (of_decide_eq_true e)

def padFace (L : ℕ) (act : Port → Prop) (v : Node) (s : ℝ) (a : Pt) :=
  let l := adapt L act v a
  tile s (center a) Lock.E Lock.N (l (a.1,a.2-1)) (l (a.1+1,a.2))
    (l (a.1,a.2+1)) (l (a.1-1,a.2))

theorem pad_bound (act : Port → Prop) (h : a ∈ carrier L designs v) (s : ℝ) :
    let l := adapt L act v a
    (ordinary s (l (a.1,a.2-1)) (l (a.1+1,a.2)) (l (a.1,a.2+1)) (l (a.1-1,a.2))).length ≤ 18 :=
  ordinary_bound s (adapt.allowed act h)

theorem pad_touch (pos : 0 < s) (sm : s ≤ 1/10000) (diff : a ≠ b)
    (i : a ∈ carrier L designs v) (j : b ∈ carrier L designs v)
    {x : V2} (ha : x ∈ padFace L act v s a) (hb : x ∈ padFace L act v s b) :
    (tilesOf L designs v).bond a b := by
  have l := tile_square pos sm ha
  have r := tile_square pos sm hb
  rcases distant diff with h|h|h|h
  · obtain ⟨eq,k⟩ := common_east l r.near h
    subst b
    exact (patch.selected j).mp (adapt_mid.mp k)
  · obtain ⟨eq,k⟩ := common_east r l.near h
    subst a
    exact (tilesOf L designs v).symm _ _ ((patch.selected i).mp (adapt_mid.mp k))
  · obtain ⟨eq,k⟩ := common_north l r.near h
    subst b
    exact (patch.selected j).mp (adapt_mid.mp k)
  · obtain ⟨eq,k⟩ := common_north r l.near h
    subst a
    exact (tilesOf L designs v).symm _ _ ((patch.selected i).mp (adapt_mid.mp k))

def movedPad (L : ℕ) (act : Port → Prop) (v : Node) (s : ℝ) (F W : Bodies) (a : Pt) :=
  body F W v '' padFace L act v s a

theorem pad_within (r : Scale s k) (b : Board Q F W s k) (a : Pt) (act : Port → Prop)
    (h : v.used (n+3*m)) : Within (moved F W v a) (movedPad (n+3*m) act v s F W a) := by
  rintro _ ⟨z,hz,rfl⟩
  rw [parallel b h z,moved,add_sub_add_right_eq_sub]
  exact (tile_square r.pos r.small hz).near

theorem pad_disjoint (r : Scale s k) (e : Board Q F W s k)
    (act : Port → Prop) (h : v.used (n+3*m)) (i : w.used (n+3*m))
    (ha : a ∈ carrier (n+3*m) designs v) (hb : b ∈ carrier (n+3*m) designs w)
    (diff : v ≠ w ∨ a ≠ b) :
    Apart (movedPad (n+3*m) act v s F W a) (movedPad (n+3*m) act w s F W b) := by
  apply (pad_within r e a act h).gap (pad_within r e b act i)
  by_cases ne : v=w
  · subst w
    exact same_gap (diff.resolve_left (not_not.mpr rfl)) F W v
  · exact apart_gap (clearance (small_steps r e) h i ne ha hb)

end VertexDecision.Trace

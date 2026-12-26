import VertexDecision.Rings
import VertexDecision.Footprint
import VertexDecision.Replace

noncomputable section
namespace VertexDecision.Trace
open Array.Spine Lock.Plate
open scoped Classical

variable {L : ℕ} {u : ℤ}

def pattern : Finset Pt :=
  {(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1),(2,0),(0,2),(-2,0),(0,-2)}

theorem twelve : pattern.card = 12 := by decide

theorem member {p q : Pt} (h : q ∈ stamp p) : q-anchor p ∈ pattern := by
  simp only [pattern,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,Prod.fst_sub,
    Prod.snd_sub,anchor]
  exact few_offsets h

def pathSet (u : ℤ) (v : Node) := expand {p | v.foot u p}

theorem path_finite (u : ℤ) (v : Node) : (pathSet u v).Finite :=
  expand_finite (Set.finite_def.mpr ⟨siteFintype v⟩)

abbrev Tile (u : ℤ) (v : Node) := ↥(pathSet u v)
instance tiles (u : ℤ) (v : Node) : Fintype (Tile u v) := (path_finite u v).fintype

theorem tile_bound (u : ℤ) (v : Node) :
    Fintype.card (Tile u v) ≤ 12*((24*u.toNat+1)*(36*u.toNat+1)) := by
  have code (p : Tile u v) : ∃ a : (↥pattern × Sites u v),
      a.1.val + anchor a.2.val = p.val := by
    obtain ⟨x,h,e⟩ := p.property
    exact ⟨(⟨_,member e⟩,⟨x,h⟩),sub_add_cancel _ _⟩
  choose f w using code
  have inj : Function.Injective f := by
    intro p q h
    exact Subtype.ext ((w p).symm.trans (by rw [h]; exact w q))
  apply (Fintype.card_le_of_injective f inj).trans
  rw [Fintype.card_prod,Fintype.card_coe,twelve]
  exact Nat.mul_le_mul_left _ (site_limit _)

theorem path_mask (u : ℤ) (v : Node) (p : Tile u v) : mask p.val.1 p.val.2 := by
  obtain ⟨_,_,h⟩ := p.property
  exact stamp_mask h

theorem disjoint (up : 0 < u) {v t : Node} (diff : v ≠ t)
    (a : Tile u v) (b : Tile u t) : ¬ near (4*u-4) a.val b.val :=
  margin (fun _ h _ e k => diff (apart up h e k)) a.property b.property

theorem gap_box (up : 0 < u) (v : Node) (x : Tile u v) (s : Slot) :
    ¬ near (16*u-2) x.val (anchor (s.bay.center u)) := by
  obtain ⟨p,f,h⟩ := x.property
  have b := bound_stamp h
  have c := clear up (v := v) f s.bay
  simp only [anchor,near,abs_lt,abs_le] at b c ⊢
  omega

theorem to_port (s : Slot) (up : 0 < u) :
    start (s.entry u) ∈ pathSet u s.left ∧ start (s.exitPt u) ∈ pathSet u s.right := by
  obtain ⟨l,r⟩ := s.ports up
  exact ⟨⟨_,l,(stamp_connected _).1⟩,⟨_,r,(stamp_connected _).1⟩⟩

def home (v : Node) (up : 0 < u) : Tile u v :=
  ⟨_,(route up v).expand_path.1⟩

theorem path_tree (up : 0 < u) (v : Node) :
    ∃ G : Cap.Links (Tile u v) (Cap.Nonroot (home v up)), G.Tree ∧
      ∀ e, step (G.left e).val (G.right e).val :=
  (route up v).expand_path.tree (path_finite _ _)

theorem total_bound (L : ℕ) (u : ℤ) :
    Fintype.card (Σ v : Body L, Tile u (node v)) ≤
      (2*L*(L+1)+1)*(12*((24*u.toNat+1)*(36*u.toNat+1))) := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun v _ => tile_bound u (node v))).trans
    (by simp [(counts L).1])

end VertexDecision.Trace

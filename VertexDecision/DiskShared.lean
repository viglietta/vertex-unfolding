import VertexDecision.DiskMap

noncomputable section
namespace VertexDecision.DiskMap
open DiskSection

variable {f g : Panel} {x y z : Pt} {i j : Index}

private theorem at_most_two {a b : Pt} (xy : x ≠ y)
    (u : x = a ∨ x = b) (v : y = a ∨ y = b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact (xy rfl).elim
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  · exact (xy rfl).elim

private theorem same_index (fg : f ≠ g) (idx : f.2 = g.2)
    (a : has f x) (b : has g x) : x = band f.2 ∨ x = band (next f.2) := by
  rcases x with k|(_|i)
  · exact (fg (Prod.ext (a.1.trans b.1.symm) idx)).elim
  · exact (fg (Prod.ext (a.trans b.symm) idx)).elim
  · rcases (show f.2 = i ∨ next f.2 = i from a) with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl

private theorem band_unique (ne : f.2 ≠ g.2)
    (a : has f (band i)) (b : has g (band i))
    (d : has f (band j)) (e : has g (band j)) : i = j := by
  have other (k : Index) (u : has f (band k)) (v : has g (band k)) :
      (f.2 = k ∧ g.2 = before k) ∨ (f.2 = before k ∧ g.2 = k) := by
    rcases (band_iff _ _).mp u with r|r <;> rcases (band_iff _ _).mp v with s|s
    · exact (ne (r.trans s.symm)).elim
    · exact .inl ⟨r,s⟩
    · exact .inr ⟨r,s⟩
    · exact (ne (r.trans s.symm)).elim
  have diff : ∀ k, before k ≠ next k := by decide
  rcases other i a b with ⟨r,s⟩|⟨r,s⟩ <;> rcases other j d e with ⟨u,v⟩|⟨u,v⟩
  · exact r.symm.trans u
  · have hit : i = before j := r.symm.trans u
    have eq : before i = j := s.symm.trans v
    exact (diff i (eq.trans (by rw [hit,next_before]))).elim
  · have hit : i = before j := s.symm.trans v
    have eq : before i = j := r.symm.trans u
    exact (diff i (eq.trans (by rw [hit,next_before]))).elim
  · exact s.symm.trans v

private def upper : Pt → Bool
  | .inr (some _) => true
  | _ => false

private theorem fiber (fg : f ≠ g) (ne : f.2 ≠ g.2)
    (a : has f x) (b : has g x) (d : has f y) (e : has g y)
    (eq : upper x = upper y) : x = y := by
  rcases x with k|(_|i) <;> rcases y with l|(_|j) <;> cases eq
  · by_cases same : k = l
    · exact congrArg Sum.inl same
    exact (fg ((rim_count same).unique ⟨a,d⟩ ⟨b,e⟩)).elim
  · exact (Bool.false_ne_true (a.1.symm.trans d)).elim
  · exact (Bool.false_ne_true (d.1.symm.trans a)).elim
  · rfl
  · exact congrArg band (band_unique ne a b d e)

private theorem common_origin : ∀ i k, sees i k → sees (before i) k → orig i = k := by decide

private theorem low_band (ne : f.2 ≠ g.2) (low : upper x = false)
    (a : has f x) (b : has g x) (d : has f (band i)) (e : has g (band i)) :
    Arc x (band i) := by
  rcases x with k|(_|j)
  · have h := a.2
    have t := b.2
    have eq : orig i = k := by
      rcases (band_iff _ _).mp d with r|r <;> rcases (band_iff _ _).mp e with s|s
      · exact (ne (r.trans s.symm)).elim
      · exact common_origin i k (r ▸ h) (s ▸ t)
      · exact common_origin i k (s ▸ t) (r ▸ h)
      · exact (ne (r.trans s.symm)).elim
    subst k
    exact Arc.spoke i
  · exact Arc.peak i
  · cases low

theorem shared (f g : Panel) (x y : Pt) (fg : f ≠ g) (xy : x ≠ y)
    (a : has f x) (b : has f y) (d : has g x) (e : has g y) :
    edge x y ∧ ∀ z, has f z → has g z → z = x ∨ z = y := by
  by_cases eq : f.2 = g.2
  · have order := at_most_two (a := band f.2) (b := band (next f.2))
      xy
      (same_index fg eq a d) (same_index fg eq b e)
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨.inl (.ledge _),fun _ l r => same_index fg eq l r⟩
    · exact ⟨.inr (.ledge _),fun _ l r => (same_index fg eq l r).symm⟩
  have diff : upper x ≠ upper y := fun k => xy (fiber fg eq a d b e k)
  constructor
  · rcases x with k|(_|i) <;> rcases y with l|(_|j) <;> try exact (diff rfl).elim
    · exact .inl (low_band eq rfl a d b e)
    · exact .inl (low_band eq rfl a d b e)
    · exact .inr (low_band eq rfl b e a d)
    · exact .inr (low_band eq rfl b e a d)
  · intro z l r
    have all : upper z = upper x ∨ upper z = upper y := by
      cases a : upper x <;> cases b : upper y <;> cases upper z <;> simp_all
    exact all.imp (fiber fg eq l r a d) (fiber fg eq l r b e)

end VertexDecision.DiskMap

import VertexDecision.DiskShortMapLinks

noncomputable section
namespace VertexDecision.DiskSection.ShortBand

variable (p : Fin 3) {f g : Panel} {x y z : Pt} {i j : Index}

private theorem at_most_two {a b : Pt} (xy : x ≠ y)
    (u : x = a ∨ x = b) (v : y = a ∨ y = b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact (xy rfl).elim
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  · exact (xy rfl).elim

private theorem same_index (fg : f ≠ g) (idx : f.2 = g.2)
    (a : has p f x) (b : has p g x) : x = band f.2 ∨ x = band (next f.2) := by
  rcases x with k|(_|i)
  · exact (fg (Prod.ext (a.1.trans b.1.symm) idx)).elim
  · exact (fg (Prod.ext (a.trans b.symm) idx)).elim
  · rcases (show f.2 = i ∨ next f.2 = i from a) with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl

private theorem band_unique (ne : f.2 ≠ g.2)
    (a : has p f (band i)) (b : has p g (band i))
    (d : has p f (band j)) (e : has p g (band j)) : i = j := by
  have other (k : Index) (u : has p f (band k)) (v : has p g (band k)) :
      (f.2 = k ∧ g.2 = before k) ∨ (f.2 = before k ∧ g.2 = k) := by
    rcases (band_iff p _ _).mp u with r|r <;> rcases (band_iff p _ _).mp v with s|s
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
    (a : has p f x) (b : has p g x) (d : has p f y) (e : has p g y)
    (eq : upper x = upper y) : x = y := by
  rcases x with k|(_|i) <;> rcases y with l|(_|j) <;> cases eq
  · by_cases same : k = l
    · exact congrArg Sum.inl same
    exact (fg ((rim_count p same).unique ⟨a,d⟩ ⟨b,e⟩)).elim
  · exact (Bool.false_ne_true (a.1.symm.trans d)).elim
  · exact (Bool.false_ne_true (d.1.symm.trans a)).elim
  · rfl
  · exact congrArg band (band_unique p ne a b d e)

set_option maxRecDepth 5000 in
private theorem common_origin : ∀ p i k, sees p i k → sees p (before i) k → orig p i = k := by decide

private theorem low_band (ne : f.2 ≠ g.2) (low : upper x = false)
    (a : has p f x) (b : has p g x) (d : has p f (band i)) (e : has p g (band i)) :
    Arc p x (band i) := by
  rcases x with k|(_|j)
  · have h := a.2
    have t := b.2
    have eq : orig p i = k := by
      rcases (band_iff p _ _).mp d with r|r <;> rcases (band_iff p _ _).mp e with s|s
      · exact (ne (r.trans s.symm)).elim
      · exact common_origin p i k (r ▸ h) (s ▸ t)
      · exact common_origin p i k (s ▸ t) (r ▸ h)
      · exact (ne (r.trans s.symm)).elim
    subst k
    exact Arc.spoke i
  · exact Arc.peak i
  · cases low

theorem shared (f g : Panel) (x y : Pt) (fg : f ≠ g) (xy : x ≠ y)
    (a : has p f x) (b : has p f y) (d : has p g x) (e : has p g y) :
    edge p x y ∧ ∀ z, has p f z → has p g z → z = x ∨ z = y := by
  by_cases eq : f.2 = g.2
  · have order := at_most_two (a := band f.2) (b := band (next f.2))
      xy
      (same_index p fg eq a d) (same_index p fg eq b e)
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨.inl (.ledge _),fun _ l r => same_index p fg eq l r⟩
    · exact ⟨.inr (.ledge _),fun _ l r => (same_index p fg eq l r).symm⟩
  have diff : upper x ≠ upper y := fun k => xy (fiber p fg eq a d b e k)
  constructor
  · rcases x with k|(_|i) <;> rcases y with l|(_|j) <;> try exact (diff rfl).elim
    · exact .inl (low_band p eq rfl a d b e)
    · exact .inl (low_band p eq rfl a d b e)
    · exact .inr (low_band p eq rfl b e a d)
    · exact .inr (low_band p eq rfl b e a d)
  · intro z l r
    have all : upper z = upper x ∨ upper z = upper y := by
      cases a : upper x <;> cases b : upper y <;> cases upper z <;> simp_all
    exact all.imp (fiber p fg eq l r a d) (fiber p fg eq l r b e)

end VertexDecision.DiskSection.ShortBand

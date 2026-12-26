import VertexDecision.DiskShortRoofPort

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

theorem resolved [Finite D] (m : Dock D E) (u : End E) (a : m.away u)
    (d : D) (mem : d ∈ m.G.region u) : ∃ v, m.away v ∧ m.G.port v = d := by
  suffices ∀ n : ℕ, ∀ w : End E, (m.G.region w).ncard = n → m.away w →
      d ∈ m.G.region w → ∃ v, m.away v ∧ m.G.port v = d from this _ _ rfl a mem
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro w rfl aw h
    rcases children_cover m.tree w h with e|⟨v,p,hv⟩
    · exact ⟨_,aw,e⟩
    exact ih _ (child_smaller m.tree p) _ rfl (m.next_away aw p).2 hv

theorem entry_exists [Finite D] (m : Dock D E) (d : D) :
    ∃ v, m.away v ∧ m.G.port v = d := by
  by_cases hit : d ∈ m.G.region (m.s,false)
  · exact resolved m _ (m.root false) d hit
  exact resolved m _ (m.root true) d (by
    by_contra miss
    exact hit ((opposite m.tree (m.s,false) d).mpr miss))

def entry [Finite D] (m : Dock D E) (d : D) := (entry_exists m d).choose

theorem addressed [Finite D] (m : Dock D E) (d : D) : m.away (entry m d) :=
  (entry_exists m d).choose_spec.1

theorem arrive [Finite D] (m : Dock D E) (d : D) : m.G.port (entry m d) = d :=
  (entry_exists m d).choose_spec.2

theorem at_entry [Finite D] (a : m.away v) : entry m (m.G.port v) = v :=
  m.away_unique (addressed _ _) a (arrive _ _)

theorem both (a : m.away v) (b : m.away (opp v)) : v.1 = m.s := by
  by_cases hit : m.G.port (m.s,false) ∈ m.G.region v
  · exact congrArg Prod.fst (a _ rfl hit).symm
  have far : m.G.port (m.s,false) ∈ m.G.region (opp v) :=
    Classical.byContradiction fun k => hit ((opposite m.tree v _).mpr k)
  exact congrArg Prod.fst (b _ rfl far).symm

def outward (m : Dock D E) (v : End E) := v.1 ≠ m.s ∧ m.away (opp v)

theorem outgoing [Finite D] (h : outward m v) : m.G.exit (entry m (m.G.port v)) v := by
  refine ⟨arrive _ _,fun e => ?_⟩
  have eq := sameEnd m.tree e (arrive m (m.G.port v))
  exact h.1 (both (eq ▸ addressed _ _) h.2)

theorem direction [Finite D] (ne : v.1 ≠ m.s) : outward m v ∨ outward m (opp v) := by
  have a := addressed m (m.G.port v)
  by_cases e : entry m (m.G.port v) = v
  · rw [e] at a
    exact .inr ⟨ne,by simpa using a⟩
  exact .inl (m.next_away a ⟨arrive _ _,fun f => e (sameEnd m.tree f (arrive _ _))⟩)

theorem child (a : m.away u) (e : m.G.exit u v) : outward m v :=
  m.next_away a e

theorem from_root (a : m.away u) (b : outward m v) (p : m.G.port u = m.G.port v) :
    m.G.exit u v := by
  refine ⟨p,fun e => ?_⟩
  have eq := sameEnd m.tree e p
  exact b.1 (both (eq ▸ a) b.2)

theorem moves_inside (a : m.away u) (b : outward m v) (p : m.G.port v ∈ m.G.region u) :
    m.G.port (opp v) ∈ m.G.region u := by
  apply (m.G.same u v _).mp p
  intro e
  have eq : u = v := by
    rcases u with ⟨i,j⟩
    rcases v with ⟨k,l⟩
    change k = i at e
    subst k
    cases j <;> cases l <;> first | rfl | exact ((opposite m.tree _ _).mp p (m.G.here _)).elim
  exact b.1 (both (eq ▸ a) b.2)

structure Garden [Finite D] (m : Dock D E) (M B : ℝ) (t' : D → ℝ) (N : ℕ) where
  big : 10000 ≤ M
  base : 0 < B
  count : 2 ≤ N
  timing : m.Descending M B N t'
  slot : End E → Index
  distinct : ∀ u v, m.G.port u = m.G.port v → slot u = slot v → u = v
  jar : ∀ d, Jar M (t' d) (slot (entry m d))
  fair : ∀ v, (jar (m.G.port v)).accepts (slot v)
  chip : ∀ d, Shell (B:=B) (jar d)
  bare_root : ∀ u : End E, u.1 = m.s → (chip (m.G.port u)).extra = ∅ ∧
    (chip (m.G.port u)).pole = (jar (m.G.port u)).atPin (slot u)

end VertexDecision.DiskSection.ShortBand.Profile.Roof

import Bridge.Column

namespace Bridge.Column

open ConvexUnfolding.SectionI.H1Cert
open Bridge.Root

private def Top (T : Triangle → Prop) : Prop :=
  ∀ f, T f → corner f 2 → f = (1,2,3) ∨ f = (2,0,3)

private theorem top_first : Top first.faces := by
  intro f hf h
  change insert (fun g => g = (0,1,2)) 3 (0,1,2) f at hf
  rcases hf with ⟨h₁, h₂⟩ | rfl | rfl | rfl
  · exact (h₂ h₁).elim
  · simp [corner] at h
  · exact .inl rfl
  · exact .inr rfl

private theorem top_insert {T : Triangle → Prop} {n a b c : Nat}
    (prev : Top T) (fresh : n ≠ 2) (ha : a ≠ 2) (hb : b ≠ 2) (hc : c ≠ 2) :
    Top (insert T n (a,b,c)) := by
  intro f hf h
  rcases hf with ⟨old, _⟩ | rfl | rfl | rfl
  · exact prev _ old h
  all_goals simp only [corner] at h; omega

private theorem top_build (flags : List Bool) : Top (build flags).faces := by
  have run (d : Disk) (g : Good d) (prev : Top d.faces) :
      Top (flags.foldl link d).faces := by
    induction flags generalizing d with
    | nil => exact prev
    | cons split flags ih =>
      apply ih (link d split) (link_good g split)
      obtain ⟨_, lower, upper, _⟩ := g
      have plain := top_insert (a := 0) (b := 1) (c := d.last) (n := d.next) prev
        (by omega) (by decide) (by decide) (by omega)
      cases split with
      | false => exact plain
      | true =>
        exact top_insert (a := d.last) (b := 0) (c := d.next) (n := d.next + 1) plain
          (by omega) (by omega) (by decide) (by omega)
  exact run first first_good top_first

theorem third_only (flags : List Bool) {x : Nat}
    (e : Dual.IntEdge corner (build flags).faces 2 x) : x = 3 := by
  obtain ⟨ne, f, g, hf, hg, diff, cf, xf, cg, xg⟩ := e
  rcases top_build flags f hf cf with rfl | rfl <;>
    rcases top_build flags g hg cg with rfl | rfl
  · exact (diff rfl).elim
  · simp only [corner] at xf xg
    omega
  · simp only [corner] at xf xg
    omega
  · exact (diff rfl).elim

theorem noThird (flags : List Bool) {kept : Nat → Nat → Prop}
    (sym : Dual.Symm kept) (firstHinge : kept 2 3) :
    ∀ x, 3 ≤ x → x < (build flags).next →
      ¬ SingleCut.Reach (Cut corner (build flags).faces kept) x 2 := by
  intro x hx _ path
  have rev : SingleCut.Reach (Cut corner (build flags).faces kept) 2 x :=
    path.reverse (fun {a b} e => ⟨Dual.ie_symm e.1, fun k => e.2 (sym b a k)⟩)
  cases rev with
  | refl => omega
  | step edge _ =>
    have eq := third_only flags edge.1
    exact edge.2 (eq.symm ▸ firstHinge)

theorem two (flags : List Bool) {kept : Nat → Nat → Prop} (sym : Dual.Symm kept)
    (conn : Dual.Conn corner kept (build flags).faces)
    (forest : Dual.Forest corner kept (build flags).faces)
    (firstHinge : kept 2 3) (x : Nat) (xn : x < (build flags).next) (ne : x ≠ 2) :
    SingleCut.Reach (Cut corner (build flags).faces kept) x 0 ∨
    SingleCut.Reach (Cut corner (build flags).faces kept) x 1 :=
  (rooted flags sym conn forest).two (noThird flags sym firstHinge) x xn ne

end Bridge.Column

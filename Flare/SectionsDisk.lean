import Flare.Sections
import Mathlib.Logic.Relation

namespace Flare.Sections

open Corner Panel Relation

private abbrev Routes := List Corner × List Corner × List Corner

private def paths : Corner → Corner → Routes
  | P,C => ([R],[A],[S,G])
  | P,E => ([R],[S,G],[A,C])
  | P,G => ([S],[A],[R,C])
  | R,A => ([P],[C],[S,G])
  | R,G => ([S],[C],[E])
  | S,A => ([P],[G],[R,C])
  | S,C => ([R],[G],[P,A])
  | S,E => ([R],[G],[P,A,C])
  | A,E => ([C],[G],[P,R])
  | _,_ => ([],[],[])

private def routes (x y : Corner) : Routes :=
  match paths x y with
  | ([],[],[]) =>
    let (a,b,c) := paths y x
    (a.reverse,b.reverse,c.reverse)
  | q => q

private def walk (x y : Corner) (s : List Corner) : Prop :=
  ∀ e ∈ (x :: s).zip (s ++ [y]), darts e.1 e.2 ∨ darts e.2 e.1

private instance (x y : Corner) (s : List Corner) : Decidable (walk x y s) := by
  unfold walk
  infer_instance

private def disjointWalks (x y : Corner) : Prop :=
  let (a,b,c) := routes x y
  walk x y a ∧ walk x y b ∧ walk x y c ∧
    (∀ u ∈ a, u ∉ b) ∧ (∀ u ∈ b, u ∉ c) ∧ (∀ u ∈ a, u ∉ c)

private instance (x y : Corner) : Decidable (disjointWalks x y) := by
  unfold disjointWalks
  dsimp only
  infer_instance

private theorem independent_paths : ∀ x y : Corner, x ≠ y → disjointWalks x y := by decide

private theorem along_walk (bad : Corner → Prop) (x y : Corner) (hx : ¬ bad x)
    (hy : ¬ bad y) (s : List Corner) (h : walk x y s) (hs : ∀ v ∈ s, ¬ bad v) :
    ReflTransGen (fun i j => ¬ bad i ∧ ¬ bad j ∧ (darts i j ∨ darts j i)) x y := by
  induction s generalizing x with
  | nil =>
    exact ReflTransGen.single ⟨hx,hy,h (x,y) (by simp)⟩
  | cons a s ih =>
    have ha := hs a (by simp)
    refine ReflTransGen.head ⟨hx,ha,h (x,a) (by simp)⟩ (ih a ha ?_ ?_)
    · exact fun e he => h e (by simp [he])
    · exact fun v hv => hs v (by simp [hv])

theorem disk_connected (bad : Corner → Prop)
    (few : ∀ a b c, bad a → bad b → bad c → a = b ∨ b = c ∨ a = c)
    (x y : Corner) (hx : ¬ bad x) (hy : ¬ bad y) :
    ReflTransGen (fun i j => ¬ bad i ∧ ¬ bad j ∧ (darts i j ∨ darts j i)) x y := by
  by_cases eq : x = y
  · subst y; exact .refl
  have h := independent_paths x y eq
  unfold disjointWalks at h
  obtain ⟨a,b,c,hpaths⟩ := show ∃ a b c, routes x y = (a,b,c) from ⟨_,_,_,rfl⟩
  rw [hpaths] at h
  obtain ⟨wa,wb,wc,ab,bc,ac⟩ := h
  by_cases ha : ∀ v ∈ a, ¬ bad v
  · exact along_walk bad x y hx hy a wa ha
  by_cases hb : ∀ v ∈ b, ¬ bad v
  · exact along_walk bad x y hx hy b wb hb
  apply along_walk bad x y hx hy c wc
  intro z hz hbad
  push Not at ha hb
  obtain ⟨u,hu,hbu⟩ := ha
  obtain ⟨v,hv,hbv⟩ := hb
  rcases few u v z hbu hbv hbad with he|he|he
  · exact ab u hu (he.symm ▸ hv)
  · exact bc v hv (he.symm ▸ hz)
  · exact ac u hu (he.symm ▸ hz)

end Flare.Sections

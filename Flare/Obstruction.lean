import Flare.Core
import Flare.Counting
import Flare.Transfer
import Flare.Packing

noncomputable section
namespace Flare.Layout
open Relation

variable {C D S : Type} {face : Face C D S → V3 → Prop} (L : Layout face)

def touches (c : C) (d : D) := ∃ a s, L.rep a = c ∧ L.joint (.inl a) (.inr (d,s))

def label : Face C D S → C ⊕ D
  | .inl c => .inl (L.rep c)
  | .inr (d,_) => .inr d

variable [Fintype C] (H : Bounds face)

include H in
theorem compatible (x y : Face C D S) (h : L.joint x y) :
    L.label x = L.label y ∨
    (∃ c d, L.label x = .inl c ∧ L.label y = .inr d ∧ L.touches c d) ∨
    (∃ c d, L.label x = .inr d ∧ L.label y = .inl c ∧ L.touches c d) := by
  rcases x with a | ⟨d,s⟩ <;> rcases y with b | ⟨e,t⟩
  · exact Or.inl (congrArg Sum.inl (L.rep_eq h))
  · exact .inr (.inl ⟨_,_,rfl,rfl,a,t,rfl,h⟩)
  · exact .inr (.inr ⟨_,_,rfl,rfl,b,s,rfl,L.reverse h⟩)
  · obtain ⟨p,hp,hq,_⟩ := h
    exact Or.inl (congrArg Sum.inr (H.separate _ _ _ _ _ hp hq))

include H in
theorem at_most_two {c : C} (d : Fin 3 → D) (inc : ∀ i, L.touches c (d i)) :
    ∃ i j, i ≠ j ∧ d i = d j := by
  have witness (i : Fin 3) :
      ∃ a s p u v, L.rep a = c ∧ face (.inl a) p ∧
        L.atPt (.inl a) p = L.atPt (.inr (d i,s)) p ∧
        face (.inr (d i,s)) p ∧ face (.inr (d i,s)) u ∧ face (.inr (d i,s)) v ∧
        Wide3 H.radius p u v := by
    obtain ⟨a,s,ha,p,hp,hq,e⟩ := inc i
    obtain ⟨u,v,hu,hv,hw⟩ := H.spread a _ s p hp hq
    exact ⟨a,s,p,u,v,ha,hp,e,hq,hu,hv,hw⟩
  choose a s p u v w using witness
  let f (i : Fin 3) : Face C D S := .inr (d i, s i)
  let o := L.atPt (.inl (a 0)) (p 0)
  have near (i : Fin 3) : sq2 (L.atPt (f i) (p i) - o) ≤ H.radius^2 := by
    dsimp only [f]
    rw [← (w i).2.2.1]
    have first := L.rep_linked (a 0)
    have last := L.rep_linked (a i)
    rw [(w 0).1] at first
    rw [(w i).1] at last
    exact L.group_bound H (ReflTransGen.trans first (L.linked_rev last))
      (w 0).2.1 (w i).2.1
  have wide (i : Fin 3) :
      Wide H.radius (L.atPt (f i) (p i)) (L.atPt (f i) (u i)) (L.atPt (f i) (v i)) := by
    obtain ⟨_,_,_,hp,hu,hv,hw⟩ := w i
    exact L.transfer hp hu hv hw
  obtain ⟨i,j,ne,x,hx,hy⟩ := packing H.radius H.radius_pos o
    (fun j => L.atPt (f j) (p j)) (fun j => L.atPt (f j) (u j)) (fun j => L.atPt (f j) (v j))
    near wide
  have interior (k : Fin 3) (h : OpenTriangle (L.atPt (f k) (p k))
      (L.atPt (f k) (u k)) (L.atPt (f k) (v k)) x) :
      Inside (face (f k)) (L.atPt (f k)) x := by
    obtain ⟨_,_,_,hp,hu,hv,_⟩ := w k
    exact L.inside_of_wide hp hu hv (wide k) h
  have eq := L.disjoint _ _ _ (interior i hx) (interior j hy)
  exact ⟨i,j,ne,congrArg Prod.fst (Sum.inr.inj eq)⟩

include H in
theorem few (c : C) (a b d : D) (ha : L.touches c a) (hb : L.touches c b)
    (hd : L.touches c d) : a = b ∨ a = d ∨ b = d := by
  let g (i : Fin 3) := if i = 0 then a else if i = 1 then b else d
  have inc (i : Fin 3) : L.touches c (g i) := by
    dsimp [g]
    split
    · exact ha
    split <;> assumption
  obtain ⟨i,j,ne,e⟩ := L.at_most_two H g inc
  fin_cases i <;> fin_cases j <;> simp [g] at ne e <;> grind

include H in
theorem lower [Fintype D] (s : S) {k : ℕ} (p : L.pieces k) :
    Fintype.card D ≤ Fintype.card C + k := by
  obtain ⟨color,ok⟩ := p
  rw [← Fintype.card_fin k]
  apply disk_count L.touches (L.few H) (fun d => color (.inr (d,s)))
  intro d e h
  exact disk_path L.touches L.label L.joint (L.compatible H) rfl rfl (ok _ _ h)

include H in
theorem family_bound [Fintype D] [Fintype S] (n : ℕ) (m : Fintype.card C = 2*n + 6)
    (r : Fintype.card D = 4*n + 8) (six : Fintype.card S = 6) :
    Fintype.card (Face C D S) = 26*n + 54 ∧
      ∀ k, L.pieces k → 2*n + 2 ≤ k := by
  constructor
  · rw [Fintype.card_sum, Fintype.card_prod, six, m, r]
    omega
  · intro k hk
    obtain ⟨s⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card S by omega)
    have h := L.lower H s hk
    omega

end Flare.Layout

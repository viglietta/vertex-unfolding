import VertexDecision.Branches

namespace VertexDecision.SectorOrder

variable {X A : Type} [LinearOrder A]
variable {t l u : X → A} {G : X → X → Prop}

def Nonalternating (t : X → A) (G : X → X → Prop) : Prop :=
  ∀ a b c d, t a < t b → t b < t c → t c < t d → G a c → G b d → G a b

structure IntervalTest (t l u : X → A) : Prop where
  contains : ∀ x, l x ≤ t x ∧ t x ≤ u x
  same : ∀ x y, l x = l y → u x = u y
  nested : ∀ x y, l x ≠ l y → l x ≤ t y → t y ≤ u x → l x < l y ∧ u y < u x

theorem IntervalTest.nonalternating (h : IntervalTest t l u) :
    Nonalternating t (fun x y => l x = l y) := by
  intro a b c d ab bc cd ac bd
  by_contra ne
  have ba := h.nested a b ne ((h.contains a).1.trans ab.le)
    (bc.le.trans ((h.contains c).2.trans_eq (h.same a c ac).symm))
  have cb := h.nested b c (fun e => ne (ac.trans e.symm)) ((h.contains b).1.trans bc.le)
    (cd.le.trans ((h.contains d).2.trans_eq (h.same b d bd).symm))
  exact (ba.1.trans cb.1).ne ac

private theorem extrema [Fintype X] (t : X → A) (e : Equivalence G) (x : X) :
    ∃ a b, G x a ∧ G x b ∧ ∀ y, G x y → t a ≤ t y ∧ t y ≤ t b := by
  classical
  let s := Finset.univ.filter (G x)
  have mem (y : X) : y ∈ s ↔ G x y := by simp [s]
  have inhabited : s.Nonempty := ⟨x,(mem x).mpr (e.refl x)⟩
  obtain ⟨a,ha,low⟩ := Finset.exists_min_image s t inhabited
  obtain ⟨b,hb,high⟩ := Finset.exists_max_image s t inhabited
  exact ⟨a,b,(mem a).mp ha,(mem b).mp hb,fun y hy =>
    ⟨low y ((mem y).mpr hy),high y ((mem y).mpr hy)⟩⟩

theorem Nonalternating.intervals [Fintype X] (h : Nonalternating t G)
    (e : Equivalence G) (inj : Function.Injective t) :
    ∃ l u, IntervalTest t l u ∧ ∀ x y, G x y ↔ l x = l y := by
  choose a b ha hb bounds using extrema t e
  have low (x y : X) (xy : G x y) : t (a x) ≤ t (a y) :=
    (bounds x _ (e.trans xy (ha y))).1
  have high (x y : X) (xy : G x y) : t (b y) ≤ t (b x) :=
    (bounds x _ (e.trans xy (hb y))).2
  have same (x y : X) : G x y ↔ t (a x) = t (a y) := by
    refine ⟨fun xy => le_antisymm (low x y xy) (low y x (e.symm xy)),fun eq => ?_⟩
    exact e.trans (ha x) ((inj eq).symm ▸ e.symm (ha y))
  refine ⟨fun x => t (a x),fun x => t (b x),⟨fun x => bounds x x (e.refl x),?_,?_⟩,same⟩
  · intro x y eq
    have xy := (same x y).mpr eq
    exact le_antisymm (high y x (e.symm xy)) (high x y xy)
  intro x y ne left right
  have diff : ¬ G x y := fun xy => ne ((same x y).mp xy)
  have apart {p q : X} (xp : G x p) (yq : G y q) : t p ≠ t q := by
    intro eq
    exact diff (e.trans xp ((inj eq).symm ▸ e.symm yq))
  have L := lt_of_le_of_ne left (apart (ha x) (e.refl y))
  have R := lt_of_le_of_ne right (apart (hb x) (e.refl y)).symm
  have ab := e.trans (e.symm (ha x)) (hb x)
  constructor
  · apply lt_of_le_of_ne _ (apart (ha x) (ha y))
    apply le_of_not_gt
    intro bad
    have joined := h (a y) (a x) y (b x) bad L R (e.symm (ha y)) ab
    exact diff (e.trans (ha x) (e.trans (e.symm joined) (e.symm (ha y))))
  · apply lt_of_le_of_ne _ (apart (hb x) (hb y)).symm
    apply le_of_not_gt
    intro bad
    exact diff (e.trans (ha x) (h (a x) y (b x) (b y) L R bad ab (hb y)))

theorem nonalternating_iff_intervals [Fintype X] (inj : Function.Injective t) :
    Equivalence G ∧ Nonalternating t G ↔
      ∃ l u, IntervalTest t l u ∧ ∀ x y, G x y ↔ l x = l y := by
  constructor
  · exact fun h => h.2.intervals h.1 inj
  rintro ⟨l,u,test,labels⟩
  have eq : G = fun x y => l x = l y :=
    funext fun x => funext fun y => propext (labels x y)
  rw [eq]
  exact ⟨⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩,test.nonalternating⟩

end VertexDecision.SectorOrder

import VertexDecision.Station

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare
open VertexDecision.Slide (Axes)

variable {s : ℝ} {a : Pattern true} {b : Pattern false} {p u v : V2}
  {A B : Set V2} {f g k l m : V2 → V2}

def world (p u v x : V2) := p + place u v x

def tagShape (s : ℝ) := tagNine (2*s) ((delta s)^2)

def pinned (s : ℝ) (p : V2) (k : V2 → V2) :=
  k 0 = p ∧ ∀ x ∈ tagShape s, ∀ y ∈ tagShape s, (1+s^2)*sq2 (k x-k y) = sq2 (x-y)

def disjointFive (A B K L M : Set V2) :=
  Apart B A ∧ Apart A K ∧ Apart B L ∧ Apart A M ∧ Apart K B ∧
  Apart L A ∧ Apart M B ∧ Apart K L ∧ Apart M K ∧ Apart M L

def legal (s : ℝ) (a : Pattern true) (b : Pattern false) (f g : V2 → V2) :=
  Rigid (face s a) f ∧ Rigid (face s b) g ∧ g 0 = f 0 ∧
  ∃ k l m, pinned s (f (short s)) k ∧ pinned s (g (short s)) l ∧ pinned s (f (long s)) m ∧
    disjointFive (f '' face s a) (g '' face s b) (k '' tagShape s) (l '' tagShape s)
      (m '' tagShape s)

theorem world_dist (axes : Axes u v) (x y : V2) :
    sq2 (world p u v x-world p u v y) = sq2 (x-y) := by
  rw [← localAt_dist (p := p) axes]
  simp only [world,localAt_place axes]

theorem world_apart (axes : Axes u v) (h : Apart A B) :
    Apart (world p u v '' A) (world p u v '' B) := by
  let x : V2 := (u.1,v.1)
  let y : V2 := (u.2,v.2)
  have transpose : Axes x y := by
    have a := axes.square E
    have b := axes.square N
    have c := axes.square (E+N)
    simp [E,N,dot2,sq2] at a b c
    constructor <;> simp [sq2,dot2,x,y]
    · linear_combination a
    · linear_combination b
    · linear_combination (c-a-b)/2
  have eq : world p u v = localAt x y (-dot2 u p,-dot2 v p) := by
    have h := expand axes p
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    funext z
    apply Prod.ext <;> simp [x,y,localAt,world,place,dot2] at a b ⊢
    · linarith
    · linarith
  rw [eq]
  exact localAt_apart transpose h

private theorem shiftFive {K L M : Set V2} (axes : Axes u v) (h : disjointFive A B K L M) :
    disjointFive (world p u v '' A) (world p u v '' B) (world p u v '' K)
      (world p u v '' L) (world p u v '' M) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := h
  exact ⟨world_apart axes h₁,world_apart axes h₂,world_apart axes h₃,world_apart axes h₄,
    world_apart axes h₅,world_apart axes h₆,world_apart axes h₇,world_apart axes h₈,
    world_apart axes h₉,world_apart axes h₁₀⟩

private theorem fixed {z : V2} (axes : Axes u v) (pin : pinned s z k) :
    pinned s (world p u v z) (world p u v ∘ k) := by
  refine ⟨by simp [pin.1],?_⟩
  intro x hx y hy
  simp only [Function.comp_apply,world_dist axes,pin.2 _ hx _ hy]

theorem pinned.copy (h : pinned s p k) : TagCopy s ((s^2/1000)^2) p (k '' tagShape s) :=
  ⟨k,h.1,Set.Subset.rfl,h.2⟩

private theorem canonical (pos : 0 < s) (sm : s ≤ 1/10000)
    (okA : a.admissible) (okB : b.admissible) :
    ∃ k l m, pinned s (short s) k ∧ pinned s (-(short s)) l ∧ pinned s (long s) m ∧
      disjointFive (face s a) (opposite (face s b)) (k '' tagShape s)
        (l '' tagShape s) (m '' tagShape s) := by
  let k := fun z => short s + down s z
  let l := Neg.neg ∘ k
  let m := fun z => long s + flipX (down s z)
  have dk : pinned s (short s) k := by
    refine ⟨by simp [k,down],?_⟩
    intro x _ y _
    simpa [k] using down_dist s x y
  have dl : pinned s (-(short s)) l := by
    refine ⟨by simp [l,dk.1],?_⟩
    intro x hx y hy
    rw [← dk.2 x hx y hy]
    congr 1
    simp [l,sq2,dot2]
    ring
  have dm : pinned s (long s) m := by
    refine ⟨by simp [m,down,flipX],?_⟩
    intro x _ y _
    simp only [m,add_sub_add_left_eq_sub]
    rw [← down_dist s x y]
    congr 1
    simp [sq2,dot2,flipX]
    ring
  refine ⟨k,l,m,dk,dl,dm,?_⟩
  rw [show l '' tagShape s = opposite (smallTag s) by
    unfold opposite smallTag
    rw [Set.image_image]
    rfl]
  exact aligned pos sm (supported pos sm okA) (supported pos sm okB)

theorem bond_iff (pos : 0 < s) (sm : s ≤ 1/10000)
    (okA : a.admissible) (okB : b.admissible) :
    legal s a b f g ↔
      ∃ u v, Axes u v ∧ (∀ x ∈ face s a, f x = f 0 + place u v x) ∧
        (∀ y ∈ face s b, g y = f 0 - place u v y) := by
  constructor
  · rintro ⟨ra,rb,anchor,k,l,m,i,j,n,ba,ak,bl,am,kb,la,mb,kl,_,_⟩
    exact (locked a b pos sm ra rb anchor i.copy j.copy n.copy
      ba ak bl am kb la mb kl).2.2
  rintro ⟨u,v,axes,fa,gb⟩
  let W := world (f 0) u v
  have f_eq (x : V2) (hx : x ∈ face s a) : f x = W x := fa _ hx
  have g_eq (x : V2) (hx : x ∈ face s b) : g x = W (-x) := by
    rw [gb _ hx]
    simp [W,world,place,sub_eq_add_neg,add_comm]
  have f_short := f_eq (short s) (contains s a (by simp [reference]))
  have g_short := g_eq (short s) (contains s b (by simp [reference]))
  have f_long := f_eq (long s) (contains s a (by simp [reference]))
  obtain ⟨k,l,m,i,j,n,d⟩ := canonical pos sm okA okB
  refine ⟨?_,?_,?_,W ∘ k,W ∘ l,W ∘ m,?_,?_,?_,?_⟩
  · intro x hx y hy
    rw [f_eq x hx,f_eq y hy]
    exact world_dist axes _ _
  · intro x hx y hy
    rw [g_eq x hx,g_eq y hy]
    unfold W
    rw [world_dist axes]
    simp [sq2,dot2]
    ring
  · rw [g_eq 0 (contains s b (by simp [reference]))]
    simp [W,world,place]
  · rw [f_short]
    exact fixed axes i
  · rw [g_short]
    exact fixed axes j
  · rw [f_long]
    exact fixed axes n
  · have imA : f '' face s a = W '' face s a := Set.image_congr f_eq
    have imB : g '' face s b = W '' opposite (face s b) := by
      unfold opposite
      rw [Set.image_image]
      exact Set.image_congr g_eq
    rw [imA,imB,Set.image_comp,Set.image_comp,Set.image_comp]
    exact shiftFive axes d

end VertexDecision.Lock.Plate

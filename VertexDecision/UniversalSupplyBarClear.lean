import VertexDecision.UniversalSupplyBarSplit

noncomputable section
namespace VertexDecision.Universal.Supply.Bank
open Flare
open VertexDecision.Universal.Bar (Node localPoint)
open VertexDecision.Universal.Bar.Node
open SocketBlock (Piece)

structure Proper (d : V2) : Prop where
  small : |d.1| ≤ 1/10000000
  lo : 99 ≤ d.2
  hi : d.2 ≤ 101

def edge (d : V2) (r : ℝ) : V2 := (d.1/2-r*d.2,d.2/2+r*d.1)
def rod (d : V2) : Set V2 :=
  {x | x = 0 ∨ x = d ∨ x = edge d (1/10^12) ∨ x = edge d (-1/10^12)}

def hat (d : V2) : Set V2 :=
  {x | x = d ∨ x = d + (4/25,3/25) ∨ x = d + (-3/25,4/25)}

def shapes (d : V2) : Piece → Set V2
  | .rack b i => rack (if b then d else 0) b i
  | .stick => rod d
  | .cap => hat d

def normal (b : Bool) (r : ℝ) : V2 := (if b then -1 else 1,r)

variable {x y d : V2} {b : Bool} {r : ℝ} {i : Node}

theorem rods (h : Proper d) (a : y ∈ rod d) :
    |y.1| ≤ y.2/10000000 ∧ |y.1-d.1| ≤ (d.2-y.2)/10000000 := by
  obtain ⟨u,v⟩ := abs_le.mp h.small
  have l := h.lo
  have g := h.hi
  rcases a with rfl|rfl|rfl|rfl <;>
    simp only [edge,Prod.fst_zero,Prod.snd_zero,abs_le] <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem tip (a : y ∈ hat d) :
    |y.1-d.1| ≤ 3/2*(y.2-d.2) ∧ d.2 ≤ y.2 ∧ y.2 ≤ d.2+1/5 := by
  rcases a with rfl|rfl|rfl <;> simp only [Prod.fst_add,Prod.snd_add,abs_le] <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem left (b : Bool) (k : |y.1-x.1| ≤ r*(x.2-y.2)) :
    dot2 (normal b r) y ≤ dot2 (normal b r) x := by
  obtain ⟨u,v⟩ := abs_le.mp k
  cases b <;> simp [normal,dot2] <;> linarith

theorem jaw (a : y ∈ rack x b (arm f 17))
    (t : if b then r = 1/10000000 ∨ r = -(3/2) else r = -1/10000000) :
    dot2 (normal f r) x ≤ dot2 (normal f r) y := by
  obtain ⟨p,k,rfl⟩ := a
  have zero : 0 ≤ dot2 (normal f r) (localPoint p) := by
    cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false] at t
    · subst r
      have b : p ∈ [Bar.hand f (28750000,0),Bar.hand f (0,0),
          Bar.hand f (10000000,-20000000),Bar.hand f (1,10000000)] := k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at b
      rcases b with rfl|rfl|rfl|rfl <;> cases f <;> norm_num [localPoint,dot2,normal,Bar.hand]
    have b : p ∈ [Bar.hand f (28750000,0),(0,0),Bar.hand f (10000000,-20000000),
        Bar.hand f (10000000,5000000)] := by
      have e : Bar.upside (Bar.hand f (28750000,0)) = Bar.hand f (28750000,0) := by cases f <;> decide
      rw [← e]
      exact k
    simp only [List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with rfl|rfl|rfl|rfl <;> cases f <;> rcases t with rfl|rfl <;>
      norm_num [localPoint,dot2,normal,Bar.hand]
  simp [dot2] at zero ⊢
  linarith only [zero]

theorem jaw_split {A : Set V2} (f : Bool)
    (t : if b then r = 1/10000000 ∨ r = -(3/2) else r = -1/10000000)
    (g : ∀ y ∈ A, |y.1-x.1| ≤ r*(x.2-y.2)) :
    Split (rack x b (arm f 17)) A := by
  apply Split.symm
  refine ⟨normal f r,_,?_,fun y a => left _ (g y a),fun _ a => jaw a t⟩
  cases f <;> simp [normal]

theorem rack_rod (h : Proper d) (b : Bool) (i : Node) :
    Split (rack (if b then d else 0) b i) (rod d) := by
  have j (f : Bool) : Split (rack (if b then d else 0) b (arm f 17)) (rod d) := by
    cases b
    · apply jaw_split (b:=false) (r:=-1/10000000) f rfl
      intro y a
      simp only [Bool.false_eq_true,ite_false,Prod.fst_zero,Prod.snd_zero,sub_zero]
      linarith only [(rods h a).1]
    apply jaw_split (b:=true) (r:=1/10000000) f (Or.inl rfl)
    intro y a
    simp only [ite_true]
    linarith only [(rods h a).2]
  rcases (classifies i).2.2 with k|rfl|rfl
  · apply remote k
    · intro y a
      obtain ⟨l,g⟩ := rods h a
      cases b <;> simp [abs_le] at * <;> constructor <;> linarith [h.hi]
    intro y a
    obtain ⟨l,g⟩ := rods h a
    cases b <;> simp <;> linarith [abs_nonneg y.1,abs_nonneg (y.1-d.1)]
  · exact j _
  exact j _

theorem rack_hat (h : Proper d) (b : Bool) (i : Node) :
    Split (rack (if b then d else 0) b i) (hat d) := by
  cases b
  · apply row_split (fun _ a => low a)
    intro y a
    linarith only [h.lo,(tip a).2.1]
  have j (f : Bool) : Split (rack d true (arm f 17)) (hat d) := by
    apply jaw_split (b:=true) (r:=-(3/2)) f (Or.inr rfl)
    intro y a
    linarith only [(tip a).1]
  rcases (classifies i).2.2 with k|rfl|rfl
  · apply remote k
    · intro y a
      simp only [ite_true]
      linarith only [(tip a).1,(tip a).2.2]
    intro y a
    simp only [ite_true]
    linarith only [(tip a).2.2]
  · exact j _
  exact j _

theorem cover (h : Proper d) (i j : Piece) (ne : i ≠ j) :
    Split (shapes d i) (shapes d j) := by
  have e : Split (rod d) (hat d) := by
    apply row_split _ (fun _ a => (tip a).2.1)
    intro y a
    linarith only [(rods h a).2,abs_nonneg (y.1-d.1)]
  rcases i with ⟨b,i⟩|_|_ <;> rcases j with ⟨c,j⟩|_|_
  · cases b <;> cases c
    · exact rack_pair 0 false (fun k => ne (congrArg _ k))
    · exact opposite h.lo _ _
    · exact (opposite h.lo _ _).symm
    exact rack_pair d true (fun k => ne (congrArg _ k))
  · exact rack_rod h b i
  · exact rack_hat h b i
  · exact (rack_rod h c j).symm
  · contradiction
  · exact e
  · exact (rack_hat h c j).symm
  · exact e.symm
  contradiction

end VertexDecision.Universal.Supply.Bank

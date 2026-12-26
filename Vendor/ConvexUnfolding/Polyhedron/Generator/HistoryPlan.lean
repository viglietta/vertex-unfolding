module

public import ConvexUnfolding.Polyhedron.Generator.CyclicHistory

/-!
# Separately checkable label, index and barycentric plans

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

The rational coefficients are deliberately separate from the integer label
replay. Kernel evaluation of combinatorial certificates never normalizes the
large fixed rational constants or the resulting arithmetic expression trees.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.HistoryPlan
open CyclicHistory StellarOrientation
open StellarHistoryJet (Birth)

abbrev Labels := Nat×Nat×Nat

def mapLabels (f : Nat → Nat) (t : Labels) : Labels := (f t.1,f t.2.1,f t.2.2)

def rotateLabels : Turn → Labels → Labels
  | .stay,t => t
  | .once,t => (t.2.1,t.2.2,t.1)
  | .twice,t => (t.2.2,t.1,t.2.1)

def children (t : Labels) (v : Nat) : List Labels :=
  [(t.2.1,t.2.2,v),(t.2.2,t.1,v),(t.1,t.2.1,v)]

structure Address where
  facetIndex : Nat
  turn : Turn
  parent : Labels
  vertex : Nat
  deriving DecidableEq, Repr

def labelStep (fs : List Labels) (a : Address) : Option (List Labels) := do
  let f ← fs[a.facetIndex]?
  if rotateLabels a.turn f=a.parent then
    return fs.take a.facetIndex++children a.parent a.vertex++fs.drop (a.facetIndex+1)
  else none

def labelRun : List Labels → List Address → Option (List Labels)
  | fs,[] => some fs
  | fs,a::as => do labelRun (←labelStep fs a) as

theorem labelRun_append (fs : List Labels) (as bs : List Address) :
    labelRun fs (as++bs)=(labelRun fs as).bind (fun mid => labelRun mid bs) := by
  induction as generalizing fs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,labelRun]
    cases he : labelStep fs a with
    | none => rfl
    | some mid => exact ih mid

theorem labelRun_append_success {fs mid out : List Labels} {as bs : List Address}
    (ha : labelRun fs as=some mid) (hb : labelRun mid bs=some out) :
    labelRun fs (as++bs)=some out := by
  rw [labelRun_append,ha]
  exact hb

def relabelAddress (f : Nat → Nat) (a : Address) : Address :=
  ⟨a.facetIndex,a.turn,mapLabels f a.parent,f a.vertex⟩

theorem rotateLabels_map (f : Nat → Nat) (r : Turn) (t : Labels) :
    rotateLabels r (mapLabels f t)=mapLabels f (rotateLabels r t) := by cases r <;> rfl

theorem children_map (f : Nat → Nat) (t : Labels) (v : Nat) :
    (children t v).map (mapLabels f)=children (mapLabels f t) (f v) := by rfl

/-- Label renaming does not change which literal parent is selected. Only a
forward implication is needed; even injectivity is unnecessary here. -/
theorem labelStep_relabel (f : Nat → Nat) (fs out : List Labels) (a : Address)
    (h : labelStep fs a=some out) :
    labelStep (fs.map (mapLabels f)) (relabelAddress f a)=some (out.map (mapLabels f)) := by
  unfold labelStep at h
  obtain ⟨t,hget,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next he =>
    cases Option.some.inj h
    simp [labelStep,relabelAddress,hget,rotateLabels_map,he,children_map]
  next he => contradiction

theorem labelRun_relabel (f : Nat → Nat) (fs out : List Labels) (as : List Address)
    (h : labelRun fs as=some out) :
    labelRun (fs.map (mapLabels f)) (as.map (relabelAddress f))=some (out.map (mapLabels f)) := by
  induction as generalizing fs with
  | nil => cases Option.some.inj h; rfl
  | cons a as ih =>
    unfold labelRun at h
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp h
    simp only [List.map_cons,labelRun,labelStep_relabel f fs mid a hm]
    exact ih mid ho

def indicesOk : Nat → List Nat → Bool
  | _,[] => true
  | n,i::is => decide (i<n) && indicesOk (n+2) is

theorem labelStep_indices (fs out : List Labels) (a : Address)
    (h : labelStep fs a=some out) : a.facetIndex<fs.length ∧ out.length=fs.length+2 := by
  unfold labelStep at h
  obtain ⟨f,hget,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases Option.some.inj h
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hget
    refine ⟨hi,?_⟩
    simp only [List.length_append,List.length_take,List.length_drop,children,
      List.length_cons,List.length_nil]
    omega
  · contradiction

theorem labelRun_indices (fs out : List Labels) (as : List Address)
    (h : labelRun fs as=some out) :
    indicesOk fs.length (as.map Address.facetIndex)=true ∧
      out.length=fs.length+2*as.length := by
  induction as generalizing fs with
  | nil => cases Option.some.inj h; simp [indicesOk]
  | cons a as ih =>
    unfold labelRun at h
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hi,hlen⟩ := labelStep_indices fs mid a hm
    obtain ⟨his,hol⟩ := ih mid ho
    rw [hlen] at his
    constructor
    · simp [indicesOk,hi,his]
    · simp only [List.length_cons]
      omega

structure Coefficients where
  b0 : Rat
  b1 : Rat
  b2 : Rat
  deriving Repr

def Coefficients.Positive (c : Coefficients) : Prop :=
  0<c.b0 ∧ 0<c.b1 ∧ 0<c.b2 ∧ c.b0+c.b1+c.b2=1

instance (c : Coefficients) : Decidable c.Positive := inferInstanceAs
  (Decidable (0<c.b0 ∧ 0<c.b1 ∧ 0<c.b2 ∧ c.b0+c.b1+c.b2=1))

def Coefficients.swap (c : Coefficients) : Coefficients := ⟨c.b0,c.b2,c.b1⟩

theorem Coefficients.swap_positive (c : Coefficients) (h : c.Positive) :
    c.swap.Positive := by
  unfold Coefficients.Positive Coefficients.swap at *
  grind

def Coefficients.birth (c : Coefficients) (relief : Rat) : Birth :=
  ⟨c.b0,c.b1,c.b2,relief⟩

theorem Coefficients.birth_positive (c : Coefficients) (relief : Rat) (h : c.Positive) :
    PositiveBirth (c.birth relief) := h

def thirds : Coefficients := ⟨1/3,1/3,1/3⟩
theorem thirds_positive : thirds.Positive := by decide +kernel

def coefficientAt (cs : List Coefficients) (i : Nat) (swap : Bool) : Coefficients :=
  let c := cs[i]?.getD thirds
  if swap then c.swap else c

theorem coefficientAt_positive (cs : List Coefficients)
    (hc : ∀ c, c∈cs → c.Positive) (i : Nat) (sw : Bool) :
    (coefficientAt cs i sw).Positive := by
  have h : (cs[i]?.getD thirds).Positive := by
    cases he : cs[i]? with
    | none => exact thirds_positive
    | some c => exact hc c (List.mem_of_getElem? he)
  cases sw with
  | false => exact h
  | true => exact Coefficients.swap_positive _ h

structure Recipe where
  address : Address
  coefficient : Nat
  swap : Bool
  deriving Repr

/-- Independent relief at each literal birth, including all signed lower
reliefs and any exact perturbation of the two active guards. -/
def actions (cs : List Coefficients) (relief : Nat → Rat) : Nat → List Recipe → List Action
  | _,[] => []
  | k,r::rs =>
    ⟨r.address.facetIndex,r.address.turn,(coefficientAt cs r.coefficient r.swap).birth (relief k)⟩ ::
      actions cs relief (k+1) rs

@[simp] theorem actions_length (cs : List Coefficients) (relief : Nat → Rat)
    (k : Nat) (rs : List Recipe) : (actions cs relief k rs).length=rs.length := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => simp [actions,ih]

theorem actions_positive (cs : List Coefficients)
    (hc : ∀ c, c∈cs → c.Positive) (relief : Nat → Rat) (k : Nat) (rs : List Recipe) :
    ∀ a, a∈actions cs relief k rs → PositiveBirth a.birth := by
  induction rs generalizing k with
  | nil => simp [actions]
  | cons r rs ih =>
    intro a ha
    simp only [actions,List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact Coefficients.birth_positive _ _ (coefficientAt_positive cs hc r.coefficient r.swap)
    · exact ih (k+1) a ha

theorem actions_indices (cs : List Coefficients) (relief : Nat → Rat)
    (k n : Nat) (rs : List Recipe) :
    CyclicHistory.indicesAccepted n (actions cs relief k rs)=
      indicesOk n (rs.map fun r => r.address.facetIndex) := by
  induction rs generalizing k n with
  | nil => rfl
  | cons r rs ih => simp only [actions,CyclicHistory.indicesAccepted,List.map_cons,indicesOk,ih]

end ConvexUnfolding.SectionC.HistoryPlan

import VertexDecision.LinkCost

namespace VertexDecision.ETR.Hinge
open Rim.Search
variable {F V : Type} [DecidableEq F] [DecidableEq V] (fs : List F)
    (vs : F → List V) (nodes : List V) (s : ℕ)

def paid (i : V) (f g a b : F) : Bool × ℕ :=
  let l := fs.map Sum.inl ++ nodes.map Sum.inr
  let z (x y : F ⊕ V) := arc fs vs i x y &&
    decide (x ≠ .inl a ∧ x ≠ .inl b ∧ y ≠ .inl a ∧ y ≠ .inl b)
  let last := visit l z (.inl f) l.length
  (Rim.Search.test l z (.inl f) (.inl g), work l z (.inl f) (arcCost s) l.length + last.length+1)

theorem paid_ok (full : ∀ f, f ∈ fs) (cover : ∀ i, i ∈ nodes)
    (len : fs.length + nodes.length ≤ s) (pos : 1 ≤ s) (i : V) (f g a b : F) :
    (paid fs vs nodes s i f g a b).1 = crossingTest fs vs nodes i f g a b ∧
    (paid fs vs nodes s i f g a b).2 ≤ Rim.Search.budget 1*s^6 := by
  refine ⟨rfl,?_⟩
  dsimp only [paid]
  apply test_cost _ _ _ _ _ pos
  · rintro (j|j)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,full j,rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j,cover j,rfl⟩)
  · simpa only [List.length_append,List.length_map] using len

def meter :=
  (fs.map fun f => ((vs f).map fun i => (fs.map fun g => (fs.map fun a =>
      (fs.map fun b => (paid fs vs nodes s i f g a b).2).sum).sum).sum).sum).sum

theorem meter_le (full : ∀ f, f ∈ fs) (cover : ∀ i, i ∈ nodes)
    (len : fs.length + nodes.length ≤ s) (pos : 1 ≤ s) (arity : ∀ f, (vs f).length ≤ s) :
    meter fs vs nodes s ≤ Rim.Search.budget 1*s^11 := by
  let B := Rim.Search.budget 1*s^6
  have L : fs.length ≤ s := by omega
  have sum {X : Type} (xs : List X) (p : X → ℕ) (k : ℕ)
      (l : xs.length ≤ s) (h : ∀ x, p x ≤ k) : (xs.map p).sum ≤ s*k :=
    (VertexDecision.Table.sumCost xs p k (fun x _ => h x)).trans (Nat.mul_le_mul_right _ l)
  apply le_trans (b := s*(s*(s*(s*(s*B)))))
  · unfold meter
    refine sum _ _ _ L (fun f => sum _ _ _ (arity f) (fun i =>
      sum _ _ _ L (fun g => sum _ _ _ L (fun a => sum _ _ _ L
        (fun b => (paid_ok fs vs nodes s full cover len pos i f g a b).2)))))
  unfold B
  exact le_of_eq (by ring)

end VertexDecision.ETR.Hinge

namespace VertexDecision.Table
open ETR

def linkWork (a : Table) :=
  if h : 0 < a.rows.length ∧ 0 < a.coordinates.length then
    Hinge.meter (List.finRange _) (a.read h).row (List.finRange _) a.size
  else 0

theorem linkWork_le {a : Table} (v : a.valid) :
    a.linkWork ≤ Rim.Search.budget 1*a.size^11 := by
  obtain ⟨P,p,_⟩ := v
  obtain ⟨h,⟨e⟩⟩ := p.read_ok
  rw [linkWork,dite_eq_left h]
  apply Hinge.meter_le _ _ _ _ (by simp) (by simp)
  · rw [List.length_finRange,List.length_finRange]
    unfold size
    omega
  · unfold size
    omega
  · intro f
    rw [e.length]
    exact p.width _

end VertexDecision.Table

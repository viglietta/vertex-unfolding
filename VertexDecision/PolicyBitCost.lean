import VertexDecision.PolicyBinary

namespace VertexDecision.PolicyPrint
open Flare Variants ETR

variable {n m b k l : ℕ}

private theorem renamed_bound {A B : Type} {x : Formula A} {s : ℕ}
    (a : A → B) {r : ℕ} (i : B ≃ Fin r) (q : x.quadratic l) (size : x.size ≤ s) :
    (Binary.body ((x.mapVars a).rename i)).length ≤ width r l * s := by
  obtain ⟨h,e⟩ := x.mapVars_preserve a l
  obtain ⟨g,f⟩ := (x.mapVars a).preserve i l
  exact (body_length (f.mpr (e.mpr q))).trans
    (Nat.mul_le_mul_left _ ((g.trans h).trans_le size))

def shortCost (n total b k : ℕ) (p : Policy) :=
  ContactOptions.Printer.contactCost n b + localCost p.canonical n total k

def bitCost (n m total b k l : ℕ) (p : Policy) :=
  slots n m + 1 + width (slots n m) (2*l+4) * budget n b +
    width (slots n m) 0 * shortCost n total b k p + 6

theorem print_length (a : Indexed n m) (d : Frame (Fin n) (Fin m)) (p : Policy)
    (degree : ∀ v, (star (List.finRange n) a.row v).length ≤ k)
    (arity : ∀ i, (a.row i).length ≤ b) (bound : CoordBound a.coord l) :
    (print a d p).length ≤ bitCost n m (corners (List.finRange n) a.row) b k l p := by
  let fs := List.finRange n
  let basic := compile fs a.row a.coord a.root
  let geo := ContactOptions.Printer.extra fs a.row p.points p.tree
  let rules := localTests fs a.row d a.root p.canonical
  let lift := (Sum.inl : Names (Fin n) (Fin m) →
    ContactOptions.Printer.Vars (Fin n) (Fin m))
  let left := (Sum.inl : ContactOptions.Printer.Vars (Fin n) (Fin m) → Vars (Fin n) (Fin m))
  let base := basic.mapVars lift
  let first := (base.mapVars left).rename (index n m)
  let second := (geo.mapVars left).rename (index n m)
  let third := rules.rename (index n m)
  have e : fs.length = n := List.length_finRange
  have u : (Binary.body first).length ≤ width (slots n m) (2*l+4) * budget n b := by
    obtain ⟨sz,q⟩ := basic.mapVars_preserve lift (2*l+4)
    have h : basic.size ≤ budget n b := (size_compile fs a.row a.coord a.root b arity).trans_eq
      (congrArg (budget · b) e)
    exact renamed_bound left (index n m) (q.mpr (quad_compile fs a.row a.coord a.root bound))
      (sz.trans_le h)
  have v : (Binary.body second).length ≤
      width (slots n m) 0 * ContactOptions.Printer.contactCost n b := by
    have g := ContactOptions.Printer.cap_extra (bits:=0) fs a.row arity p.points p.tree
    rw [e] at g
    exact renamed_bound left (index n m) g.1 g.2
  have w : (Binary.body third).length ≤
      width (slots n m) 0 * localCost p.canonical n (corners fs a.row) k := by
    have h := bound_local (bits:=0) fs a.row d degree a.root p.canonical
    rw [e] at h
    obtain ⟨sz,q⟩ := rules.preserve (index n m) 0
    exact (body_length (q.mpr h.quad)).trans (Nat.mul_le_mul_left _ (sz.trans_le h.small))
  change (Binary.sentence (.and (.and first second) third)).length ≤
    bitCost n m (corners fs a.row) b k l p
  simp only [Binary.sentence,Binary.unary,Binary.body,List.length_append,List.length_cons,
    List.length_replicate,List.length_nil,bitCost,shortCost,mul_add]
  omega

def maximumLocal (s : ℕ) :=
  merge (pairCost s s s 15) (merge (parentCost s s s)
    (merge (times s 17)
      (merge (pairCost s s s (times s (times s 19)))
        (merge (pairCost s s s (times s 185)) (pairCost s s s (pairCost s s s 377))))))

theorem local_le {t s : ℕ} (p : Policy) (hn : n ≤ s) (ht : t ≤ s) (hk : k ≤ s) :
    localCost p n t k ≤ maximumLocal s := by
  have omitRule {a b : ℕ} (u : Bool) (ab : a ≤ b) (pos : 1 ≤ b) : charge u a ≤ b := by
    unfold charge
    split
    · exact ab
    exact pos
  unfold localCost maximumLocal merge ContactOptions.Printer.join
  gcongr
  all_goals try apply omitRule
  all_goals
    simp only [pairCost,rowCost,parentCost,times,ContactOptions.Printer.repeatCost]
    first | exact Nat.le_add_left _ _ | gcongr

theorem short_le {t s : ℕ} (p : Policy) (hn : n ≤ s) (ht : t ≤ s) (hb : b ≤ s)
    (hk : k ≤ s) : shortCost n t b k p ≤ ContactOptions.Printer.contactCost s s + maximumLocal s := by
  refine Nat.add_le_add ?_ (local_le _ hn ht hk)
  unfold ContactOptions.Printer.contactCost ContactOptions.Printer.vertexCost
    ContactOptions.Printer.pinsCost ContactOptions.Printer.arrowsCost
    ContactOptions.Printer.lineCost ContactOptions.Printer.join ContactOptions.Printer.repeatCost
  dsimp only
  gcongr

theorem constants {s : ℕ} (hs : 1 ≤ s) :
    budget s s ≤ 103*s^3 ∧ ContactOptions.Printer.contactCost s s ≤ 311*s^4 ∧
    maximumLocal s ≤ 671*s^4 ∧ slots s s ≤ 19*s^3 := by
  have a : s ≤ s^2 := by simpa using Nat.pow_le_pow_right hs (show 1 ≤ 2 by decide)
  have b : s^2 ≤ s^3 := Nat.pow_le_pow_right hs (by decide)
  have c : s^3 ≤ s^4 := Nat.pow_le_pow_right hs (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · unfold budget
    ring_nf
    omega
  · unfold ContactOptions.Printer.contactCost ContactOptions.Printer.vertexCost
      ContactOptions.Printer.pinsCost ContactOptions.Printer.arrowsCost
      ContactOptions.Printer.lineCost ContactOptions.Printer.join ContactOptions.Printer.repeatCost
    ring_nf
    omega
  · unfold maximumLocal pairCost rowCost parentCost merge times
      ContactOptions.Printer.join ContactOptions.Printer.repeatCost
    ring_nf
    omega
  rw [slot_count]
  ring_nf
  omega

end VertexDecision.PolicyPrint

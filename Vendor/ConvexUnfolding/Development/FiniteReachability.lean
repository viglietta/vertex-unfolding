module

public import ConvexUnfolding.Development.ConnectedDevelopment

/-!
# Short hinge paths and executable connectivity certificates

Copyright (c) 2026 Robert D. Barish. Apache-2.0.

Finite reachability has a simple path of fewer than F edges in an F-vertex
graph. The proof removes repeated vertices and supplies the quantitative bound
needed for rational development certificates. A separate recursive Boolean
path checker has proved finite-walk semantics; it does not query reachability.
-/

@[expose] public section

namespace ConvexUnfolding.FiniteReachability

open ConnectedDevelopment TriangleSemantics SpatialDevelopmentCertificate

/-- A finite walk records each destination vertex, omitting the starting vertex. -/
inductive Walk (R : Nat → Nat → Prop) : Nat → List Nat → Nat → Prop where
  | nil (a) : Walk R a [] a
  | cons {a b c xs} : R a b → Walk R b xs c → Walk R a (b::xs) c

/-- Appending one actual edge extends a walk. -/
theorem walk_append_step (R : Nat → Nat → Prop) (a b c : Nat) (xs : List Nat)
    (h : Walk R a xs b) (he : R b c) : Walk R a (xs++[c]) c := by
  induction h with
  | nil => exact .cons he (.nil _)
  | cons hedge htail ih => exact .cons hedge (ih he)

/-- Every visited destination is reached by a sublist prefix walk. -/
theorem walk_prefix (R : Nat → Nat → Prop) (a b j : Nat) (xs : List Nat)
    (h : Walk R a xs b) (hj : j∈xs) :
    ∃ys, Walk R a ys j ∧ ys.Sublist xs := by
  induction h with
  | nil => simp at hj
  | @cons a b c xs hedge htail ih =>
      rcases List.mem_cons.mp hj with heq | hrest
      · subst j
        exact ⟨[b],.cons hedge (.nil b),by simp⟩
      · obtain ⟨ys,hy,hsub⟩ := ih hrest
        exact ⟨b::ys,.cons hedge hy,hsub.cons_cons b⟩

/-- Reachability never needs to revisit a vertex. This construction deletes
loops when a newly reached endpoint was already present. -/
theorem reach_simple_walk (R : Nat → Nat → Prop) (start goal : Nat)
    (h : Reach R start goal) :
    ∃xs, Walk R start xs goal ∧ (start::xs).Nodup := by
  induction h with
  | refl => exact ⟨[],.nil _,by simp⟩
  | @step i j hpath hedge ih =>
      obtain ⟨xs,hwalk,hnodup⟩ := ih
      by_cases hm : j∈start::xs
      · rcases List.mem_cons.mp hm with heq | hmem
        · subst j
          exact ⟨[],.nil _,by simp⟩
        · obtain ⟨ys,hy,hsub⟩ := walk_prefix R start i j xs hwalk hmem
          exact ⟨ys,hy,(hsub.cons_cons start).nodup hnodup⟩
      · refine ⟨xs++[j],walk_append_step R start i j xs hwalk hedge,?_⟩
        have h : ((start::xs)++[j]).Nodup := by
          apply List.nodup_append.mpr
          refine ⟨hnodup,by simp,?_⟩
          intro a ha b hb
          have hb' : b=j := by simpa using hb
          subst b
          intro heq
          exact hm (heq ▸ ha)
        exact h

/-- All destinations of a bounded-edge walk stay in the finite vertex range. -/
theorem walk_destinations_bounded (R : Nat → Nat → Prop) (F a b : Nat) (xs : List Nat)
    (hR : ∀i j, R i j → j<F) (h : Walk R a xs b) : ∀v∈xs, v<F := by
  induction h with
  | nil => simp
  | @cons a b c xs hedge htail ih =>
      intro v hv
      rcases List.mem_cons.mp hv with heq | hm
      · have hh := hR _ _ hedge
        simpa only [heq] using hh
      · exact ih v hm

/-- Every path in an F-vertex graph has a simple replacement of at most F−1
edges. The strict inequality also covers the zero-edge root path. -/
theorem reach_short_walk (R : Nat → Nat → Prop) (F start goal : Nat)
    (hstart : start<F) (hR : ∀i j, R i j → j<F) (h : Reach R start goal) :
    ∃xs, Walk R start xs goal ∧ xs.length<F := by
  obtain ⟨xs,hw,hn⟩ := reach_simple_walk R start goal h
  have hb := walk_destinations_bounded R F start goal xs hR hw
  have hs : start::xs ⊆ List.range F := by
    intro v hv
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hv with rfl | hm
    · exact hstart
    · exact hb v hm
  have hlen := hn.length_le_of_subset hs
  simp only [List.length_cons,List.length_range] at hlen
  exact ⟨xs,hw,by omega⟩

/-- Concatenating two finite reachability derivations preserves reachability. -/
theorem reach_trans (R : Nat → Nat → Prop) (a b c : Nat)
    (hab : Reach R a b) (hbc : Reach R b c) : Reach R a c := by
  induction hbc with
  | refl => exact hab
  | step hpath hedge ih => exact .step ih hedge

/-- An explicit finite walk is a reachability derivation. -/
theorem walk_reach (R : Nat → Nat → Prop) (a b : Nat) (xs : List Nat)
    (h : Walk R a xs b) : Reach R a b := by
  induction h with
  | nil => exact .refl
  | @cons a b c xs hedge htail ih =>
      exact reach_trans R a b c (.step .refl hedge) ih

/-- Execute every edge check and verify the final endpoint. -/
def checkWalk (edge : Nat → Nat → Bool) (start : Nat) (steps : List Nat)
    (goal : Nat) : Bool :=
  match steps with
  | [] => decide (start=goal)
  | v::vs => edge start v && checkWalk edge v vs goal

/-- The executable walk checker is equivalent to the separately defined walk. -/
theorem checkWalk_correct (edge : Nat → Nat → Bool) (start goal : Nat) (steps : List Nat) :
    checkWalk edge start steps goal=true ↔ Walk (fun a b => edge a b=true) start steps goal := by
  induction steps generalizing start with
  | nil =>
      simp only [checkWalk,decide_eq_true_eq]
      constructor
      · intro h; subst goal; exact .nil _
      · intro h; cases h; rfl
  | cons v vs ih =>
      simp only [checkWalk,Bool.and_eq_true,ih]
      constructor
      · intro ⟨h1,h2⟩; exact .cons h1 h2
      · intro h; cases h with | cons h1 h2 => exact ⟨h1,h2⟩

/-- A walk remains a walk when each edge is preserved. -/
theorem walk_map (R T : Nat → Nat → Prop) (h : ∀a b, R a b → T a b)
    (a b : Nat) (xs : List Nat) (hw : Walk R a xs b) : Walk T a xs b := by
  induction hw with
  | nil => exact .nil _
  | cons he ht ih => exact .cons (h _ _ he) ih

/-- The actual hinge relation is a finite check of spatial identities,
planar identities, and distinct corner indices. No graph search is hidden here. -/
def checkHinge (F : Nat) (faces : Nat → SpatialTriangle) (q : Nat → Triangle Rat)
    (i j : Nat) : Bool := by
  letI : Decidable (Hinged F faces q i j) := by
    unfold Hinged
    infer_instance
  exact decide (Hinged F faces q i j)

theorem checkHinge_correct (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) (i j : Nat) :
    checkHinge F faces q i j=true ↔ Hinged F faces q i j := by
  simp only [checkHinge,decide_eq_true_eq]

/-- The recursive rational hinge-walk checker verifies a literal finite walk. -/
theorem checkHingeWalk_correct (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) (start goal : Nat) (steps : List Nat) :
    checkWalk (checkHinge F faces q) start steps goal=true ↔
      Walk (Hinged F faces q) start steps goal := by
  rw [checkWalk_correct]
  exact ⟨walk_map _ _ (fun i j => (checkHinge_correct F faces q i j).mp) start goal steps,
    walk_map _ _ (fun i j => (checkHinge_correct F faces q i j).mpr) start goal steps⟩

/-- One short path to each face is a finite executable connectivity certificate. -/
def checkConnectivity (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) (paths : Nat → List Nat) : Bool :=
  decide (0<F) && (List.range F).all (fun i =>
    decide ((paths i).length<F) && checkWalk (checkHinge F faces q) 0 (paths i) i)

/-- The connectivity test has exactly its claimed bounded finite-walk semantics. -/
theorem checkConnectivity_correct (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) (paths : Nat → List Nat) :
    checkConnectivity F faces q paths=true ↔ 0<F ∧
      ∀i, i<F → (paths i).length<F ∧ Walk (Hinged F faces q) 0 (paths i) i := by
  simp only [checkConnectivity,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range,checkHingeWalk_correct]

/-- Every accepted path certificate proves actual geometric hinge connectivity. -/
theorem checkConnectivity_sound (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) (paths : Nat → List Nat)
    (h : checkConnectivity F faces q paths=true) : Connected F faces q := by
  have hp := (checkConnectivity_correct F faces q paths).mp h
  intro i hi
  exact walk_reach _ 0 i (paths i) (hp.2 i hi).2

/-- Every genuinely connected rational development has such a short-path
certificate. The bound follows from loop removal, not a certificate hypothesis. -/
theorem checkConnectivity_complete (F : Nat) (hF : 0<F) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) (hc : Connected F faces q) :
    ∃paths : Nat → List Nat, checkConnectivity F faces q paths=true := by
  classical
  have hp : ∀i, i<F → ∃xs, Walk (Hinged F faces q) 0 xs i ∧ xs.length<F := by
    intro i hi
    exact reach_short_walk _ F 0 i hF (fun _ _ he => he.2.1) (hc i hi)
  let paths := fun i => if hi : i<F then Classical.choose (hp i hi) else []
  refine ⟨paths,(checkConnectivity_correct F faces q paths).mpr ⟨hF,?_⟩⟩
  intro i hi
  dsimp only [paths]
  rw [dite_eq_left hi]
  exact (Classical.choose_spec (hp i hi)).symm

/-- The sum of bounded list entries is at most its length times their bound. -/
theorem sum_map_bounded (xs : List Nat) (f : Nat → Nat) (B : Nat)
    (h : ∀i∈xs, f i≤B) : (xs.map f).sum≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht : ∀i∈xs, f i≤B := by intro i hi; exact h i (by simp [hi])
      have hh := ih ht
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega

/-- An accepted connectivity certificate contains at most F² edge steps.
Every recorded index is also below F by its checked hinge. -/
theorem checkConnectivity_size (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) (paths : Nat → List Nat)
    (h : checkConnectivity F faces q paths=true) :
    ((List.range F).map (fun i => (paths i).length)).sum≤F*F ∧
      ∀i, i<F → ∀j∈paths i, j<F := by
  obtain ⟨_,hp⟩ := (checkConnectivity_correct F faces q paths).mp h
  constructor
  · have hb : ∀i∈List.range F, (paths i).length≤F := by
      intro i hi
      have hh := (hp i (List.mem_range.mp hi)).1
      omega
    simpa only [List.length_range] using sum_map_bounded (List.range F) _ F hb
  · intro i hi
    exact walk_destinations_bounded _ F 0 i (paths i) (fun _ _ he => he.2.1) (hp i hi).2

end ConvexUnfolding.FiniteReachability

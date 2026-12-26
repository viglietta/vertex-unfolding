import Bridge.TwoSound

namespace Bridge.TwoRows
open Complexity SAT ThreeSAT SingleCut SourceFlip
set_option maxHeartbeats 700000

variable {n : Nat} {I F : CNF} {a b : Assignment}

def Shared (a b : Assignment) (c : Clause) : Prop :=
  ∃ l ∈ c, evalLiteral a l = true ∧ evalLiteral b l = true

def Clean (c : Clause) : Prop := ∀ i, neg i ∈ c → pos i ∉ c

theorem clean_shared {c : Clause} (h : Near a b) (hc : Clean c)
    (p : evalClause a c = true) (q : evalClause b c = true) : Shared a b c := by
  obtain ⟨k,e⟩ := h
  obtain ⟨⟨i,r⟩,hi,t⟩ := List.any_eq_true.mp p
  obtain ⟨⟨j,s⟩,hj,u⟩ := List.any_eq_true.mp q
  by_cases d : i = k
  · by_cases f : j = k
    · subst i j
      cases r <;> cases s
      · exact ⟨_,hi,t,u⟩
      · exact (hc k hi hj).elim
      · exact (hc k hj hi).elim
      · exact ⟨_,hi,t,u⟩
    · exact ⟨_,hj,by simpa [evalLiteral,e j f] using u,u⟩
  · exact ⟨_,hi,t,by simpa [evalLiteral,e i d] using t⟩

theorem basic (n : Nat) {c : Clause}
    (hc : c ∈ controls ++ (List.range n).reverse.flatMap (locks n)) : Clean c := by
  simp only [List.mem_append,List.mem_flatMap,List.mem_reverse,List.mem_range] at hc
  rcases hc with h|⟨i,hi,h⟩
  · simp [controls] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [Clean,neg,pos]
  · simp [locks,tie] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Clean,neg,pos] <;> omega

theorem xfixed (p : Legal n I F a) (q : Legal n I F b) (h : Near a b)
    (u : a 1 = true) : AgreesBelow n (X a) (X b) := by
  by_cases v : b 1 = true
  · exact keepX p q h u v
  obtain ⟨k,hk⟩ := h
  have : k = 1 := by
    by_cases d : 1 = k
    · exact d.symm
    · exact (v ((hk _ d).symm.trans u)).elim
  exact fun i _ => hk _ (by omega)

theorem pairfixed (p : Legal n I F a) (q : Legal n I F b) (h : Near a b)
    (u : a 1 = true) (v : a 2 = true) : AgreesBelow (2*n) (X a) (X b) := by
  intro i hi
  by_cases w : i < n
  · exact xfixed p q h u _ w
  by_cases y : b 2 = true
  · have d := keepY p q h v y (i-n) (by omega)
    unfold Y at d
    rwa [show n + (i-n) = i by omega] at d
  obtain ⟨k,hk⟩ := h
  have : k = 2 := by
    by_cases d : 2 = k
    · exact d.symm
    · exact (y ((hk _ d).symm.trans v)).elim
  exact hk _ (by omega)

theorem gate_shared {g c : Clause} (h : Near a b) (clean : Clean g)
    (small : ClauseBelow n c)
    (p : evalClause a (g ++ c.map shift) = true)
    (q : evalClause b (g ++ c.map shift) = true)
    (same : evalClause a g = false ∨ evalClause b g = false → AgreesBelow n (X a) (X b)) :
    Shared a b (g ++ c.map shift) := by
  by_cases e : evalClause a g = false ∨ evalClause b g = false
  · have transfer (l : Literal) (hl : l ∈ c.map shift) : evalLiteral a l = evalLiteral b l := by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
      have d := same e _ (small _ ht)
      unfold X at d
      simp [evalLiteral,shift,d]
      rfl
    rw [evalClause_append] at p q
    cases e with
    | inl u =>
      obtain ⟨l,hl,t⟩ := List.any_eq_true.mp (show evalClause a (c.map shift) = true by simp [u] at p; exact p)
      exact ⟨_,List.mem_append_right _ hl,t,(transfer l hl).symm.trans t⟩
    | inr v =>
      obtain ⟨l,hl,t⟩ := List.any_eq_true.mp (show evalClause b (c.map shift) = true by simp [v] at q; exact q)
      exact ⟨_,List.mem_append_right _ hl,(transfer l hl).trans t,t⟩
  · obtain ⟨l,hl,t,u⟩ := clean_shared h clean (by grind) (by grind)
    exact ⟨_,List.mem_append_left _ hl,t,u⟩

theorem safe (bi : CNFBelow n I) (bf : CNFBelow (2*n) F)
    (h : Step (system n I F) a b) : Safe (system n I F) a b := by
  obtain ⟨ha,hb,d⟩ := h
  have p := (valid n I F a).mp ha
  have q := (valid n I F b).mp hb
  have d' : Near b a := by
    obtain ⟨k,hk⟩ := d
    exact ⟨k,fun j hj => (hk j hj).symm⟩
  refine ⟨d,?_⟩
  intro c hc
  have u := List.all_eq_true.mp ha _ hc
  have v := List.all_eq_true.mp hb _ hc
  simp only [system,guarded,List.mem_append,List.mem_map] at hc
  rcases hc with (((e|e)|⟨l,t,rfl⟩)|⟨l,t,rfl⟩)
  · exact clean_shared d (basic n (List.mem_append_left _ e)) u v
  · exact clean_shared d (basic n (List.mem_append_right _ e)) u v
  · apply gate_shared d (by simp [Clean,neg,pos]) (bi _ t) u v
    simp only [evalClause_cons,evalClause_nil,eval_neg,eval_pos]
    rintro (e|e)
    · exact xfixed p q d (by grind)
    · exact fun i hi => (xfixed q p d' (by grind) i hi).symm
  · apply gate_shared d (by simp [Clean,neg,pos]) (bf _ t) u v
    simp only [evalClause_cons,evalClause_nil,eval_neg,eval_pos]
    rintro (e|e)
    · exact pairfixed p q d (by grind) (by grind)
    · exact fun i hi => (pairfixed q p d' (by grind) (by grind) i hi).symm

end Bridge.TwoRows

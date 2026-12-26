module

public import ConvexUnfolding.Nets.Fibers.ReachTools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The source-patch dual graph for every number of sources

Combinatorial model of the source patch of the design notes Section 1.3
 for an arbitrary number `N` of sources. Faces are
numbered `2i` (`(A_{i-1},X0,A_i)`, the wide face `(X2,X0,A_0)` for `i=0`),
`2i+1` (`(X1,A_{i-1},A_i)`, the wide face `(X1,X2,A_0)` for `i=0`) and `2N` (the
terminal face `(X0,X1,A_{N-1})`); the source-internal label `3i+k` is the rung
`A_{i-1}A_i` (`X2A_0` for `i=0`) for `k=0`, the spoke `X0A_i` for `k=1`, the spoke
`X1A_i` for `k=2`. A source mask is a word `S` of `3N` bits, `true` = retained hinge.

Proved here, for every `N` (no instance computation):

* `patchTree_iff_run`: `S` is a dual spanning tree of the `2N+1` source faces
  (`PatchTree`: `2N` retained hinges and connectivity) iff an explicit three-state
  transfer automaton `run` accepts `S` (ends in state `sf`).
* the automaton transitions of the open ladder (`dct_succ`, `dst_succ`), the
  lower bounds on retained hinges (`dual_lower_bounds`) and `dual_run`.

The
link between this numbering and the constructor's emitted labels is in
`ConvexUnfolding.Nets.Fibers.SourcePatchLabels`; the primal (cut-forest) side is `ConvexUnfolding.Nets.Fibers.SourcePatchCuts`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionG.SourcePatchDual

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools

def bit (S : List Bool) (e : Nat) : Bool := S.getD e false

theorem bit_append_lt {S t : List Bool} {N e : Nat} (hS : S.length=3*N) (h : e<3*N) :
    bit (S++t) e=bit S e := by
  unfold bit; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show e<S.length by omega)]

theorem bit_append_at {S : List Bool} {N : Nat} (a b c : Bool) (hS : S.length=3*N) (k : Nat) :
    bit (S++[a,b,c]) (3*N+k)=[a,b,c].getD k false := by
  unfold bit
  have h : 3*N+k=S.length+k := by omega
  rw [h]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

def ladderEnds (i k : Nat) : Nat × Nat :=
  if k=0 then (2*i,2*i+1) else if k=1 then (2*i,2*i+2) else (2*i+1,2*i+3)

def HAdj (N : Nat) (S : List Bool) (f g : Nat) : Prop :=
  ∃i k, i<N ∧ k<3 ∧ bit S (3*i+k)=true ∧ Joins (ladderEnds i k) f g

theorem hadj_symm (N : Nat) (S : List Bool) : ∀u v, HAdj N S u v → HAdj N S v u := by
  rintro u v ⟨i,k,hi,hk,hb,hj⟩; exact ⟨i,k,hi,hk,hb,joins_symm hj⟩

theorem hadj_bound {N : Nat} {S : List Bool} {u v : Nat} (h : HAdj N S u v) :
    u≤2*N+1 ∧ v≤2*N+1 := by
  obtain ⟨i,k,hi,hk,_,hj⟩ := h
  unfold Joins ladderEnds at hj
  split at hj <;> (try split at hj) <;> simp at hj <;> omega

theorem hadj_succ {N : Nat} {S : List Bool} (a b c : Bool) (hS : S.length=3*N) (f g : Nat) :
    HAdj (N+1) (S++[a,b,c]) f g ↔ HAdj N S f g ∨ (a=true ∧ Joins (2*N,2*N+1) f g) ∨
      (b=true ∧ Joins (2*N,2*N+2) f g) ∨ (c=true ∧ Joins (2*N+1,2*N+3) f g) := by
  constructor
  · rintro ⟨i,k,hi,hk,hb,hj⟩
    by_cases hiN : i<N
    · rw [bit_append_lt hS (by omega)] at hb
      exact Or.inl ⟨i,k,hiN,hk,hb,hj⟩
    · have hiE : i=N := by omega
      subst hiE
      rw [bit_append_at a b c hS k] at hb
      have hk3 : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases hk3 with rfl|rfl|rfl
      · exact Or.inr (Or.inl ⟨by simpa using hb,by simpa [ladderEnds] using hj⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by simpa using hb,by simpa [ladderEnds] using hj⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by simpa using hb,by simpa [ladderEnds] using hj⟩))
  · rintro (⟨i,k,hi,hk,hb,hj⟩|⟨ha,hj⟩|⟨hb,hj⟩|⟨hc,hj⟩)
    · exact ⟨i,k,by omega,hk,by rw [bit_append_lt hS (by omega)]; exact hb,hj⟩
    · exact ⟨N,0,by omega,by omega,by rw [bit_append_at a b c hS 0]; simpa using ha,
        by simpa [ladderEnds] using hj⟩
    · exact ⟨N,1,by omega,by omega,by rw [bit_append_at a b c hS 1]; simpa using hb,
        by simpa [ladderEnds] using hj⟩
    · exact ⟨N,2,by omega,by omega,by rw [bit_append_at a b c hS 2]; simpa using hc,
        by simpa [ladderEnds] using hj⟩


/-- Reachability in the open ladder `H_N` (top face split into `2N`, `2N+1`). -/
abbrev HR (N : Nat) (S : List Bool) := Reach (HAdj N S)

/-- `H_N` together with the optional new rung `2N -- 2N+1`. -/
def RA (N : Nat) (S : List Bool) (a : Bool) (u v : Nat) : Prop :=
  HAdj N S u v ∨ (a=true ∧ Joins (2*N,2*N+1) u v)

theorem ra_symm (N : Nat) (S : List Bool) (a : Bool) : ∀u v, RA N S a u v → RA N S a v u := by
  rintro u v (h|⟨ha,hj⟩)
  · exact Or.inl (hadj_symm N S u v h)
  · exact Or.inr ⟨ha,joins_symm hj⟩

/-- Collapse the two new frontier faces onto the old ones. -/
def proj (N u : Nat) : Nat := if u=2*N+2 then 2*N else if u=2*N+3 then 2*N+1 else u

theorem proj_old {N u : Nat} (hu : u≤2*N+1) : proj N u=u := by
  unfold proj; split <;> (try split) <;> omega

section Succ
variable {N : Nat} {S : List Bool} (a b c : Bool) (hS : S.length=3*N)
include hS

theorem ra_sub_succ : ∀u v, RA N S a u v → HAdj (N+1) (S++[a,b,c]) u v := by
  rintro u v (h|⟨ha,hj⟩)
  · exact (hadj_succ a b c hS u v).mpr (Or.inl h)
  · exact (hadj_succ a b c hS u v).mpr (Or.inr (Or.inl ⟨ha,hj⟩))

theorem succ_proj : ∀u v, HAdj (N+1) (S++[a,b,c]) u v →
    RA N S a (proj N u) (proj N v) ∨ proj N u=proj N v := by
  intro u v h
  rcases (hadj_succ a b c hS u v).mp h with h|⟨ha,hj⟩|⟨_,hj⟩|⟨_,hj⟩
  · have hb := hadj_bound h
    left; left; rw [proj_old hb.1,proj_old hb.2]; exact h
  · left; right; refine ⟨ha,?_⟩; unfold Joins at hj ⊢; unfold proj
    repeat' split
    all_goals omega
  · right; unfold Joins at hj; unfold proj
    repeat' split
    all_goals omega
  · right; unfold Joins at hj; unfold proj
    repeat' split
    all_goals omega

theorem succ_reach_old {f g : Nat} (hf : f≤2*N+1) (hg : g≤2*N+1) :
    Reach (HAdj (N+1) (S++[a,b,c])) f g ↔ Reach (RA N S a) f g := by
  constructor
  · intro h
    have := reach_image (proj N) (succ_proj a b c hS) h
    rwa [proj_old hf,proj_old hg] at this
  · exact reach_mono (ra_sub_succ a b c hS)

theorem succ_x_isolated (hb : b=false) : ∀u, ¬HAdj (N+1) (S++[a,b,c]) u (2*N+2) := by
  intro u h
  rcases (hadj_succ a b c hS u _).mp h with h|⟨_,hj⟩|⟨hb',_⟩|⟨_,hj⟩
  · have := hadj_bound h; omega
  · unfold Joins at hj; omega
  · rw [hb] at hb'; exact absurd hb' (by decide)
  · unfold Joins at hj; omega

theorem succ_y_isolated (hc : c=false) : ∀u, ¬HAdj (N+1) (S++[a,b,c]) u (2*N+3) := by
  intro u h
  rcases (hadj_succ a b c hS u _).mp h with h|⟨_,hj⟩|⟨_,hj⟩|⟨hc',_⟩
  · have := hadj_bound h; omega
  · unfold Joins at hj; omega
  · unfold Joins at hj; omega
  · rw [hc] at hc'; exact absurd hc' (by decide)

theorem succ_reach_x {f : Nat} (hf : f≤2*N+1) :
    Reach (HAdj (N+1) (S++[a,b,c])) f (2*N+2) ↔ b=true ∧ Reach (RA N S a) f (2*N) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · cases hb : b
      · have := reach_isolated (succ_x_isolated a b c hS hb) h; omega
      · rfl
    · have := reach_image (proj N) (succ_proj a b c hS) h
      rw [proj_old hf] at this; simpa [proj] using this
  · rintro ⟨hb,h⟩
    refine reach_trans ((succ_reach_old a b c hS hf (by omega)).mpr h) (reach_single ?_)
    exact (hadj_succ a b c hS _ _).mpr (Or.inr (Or.inr (Or.inl ⟨hb,Or.inl ⟨rfl,rfl⟩⟩)))

theorem succ_reach_y {f : Nat} (hf : f≤2*N+1) :
    Reach (HAdj (N+1) (S++[a,b,c])) f (2*N+3) ↔ c=true ∧ Reach (RA N S a) f (2*N+1) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · cases hc : c
      · have := reach_isolated (succ_y_isolated a b c hS hc) h; omega
      · rfl
    · have := reach_image (proj N) (succ_proj a b c hS) h
      rw [proj_old hf] at this; simpa [proj] using this
  · rintro ⟨hc,h⟩
    refine reach_trans ((succ_reach_old a b c hS hf (by omega)).mpr h) (reach_single ?_)
    exact (hadj_succ a b c hS _ _).mpr (Or.inr (Or.inr (Or.inr ⟨hc,Or.inl ⟨rfl,rfl⟩⟩)))

theorem succ_reach_yx :
    Reach (HAdj (N+1) (S++[a,b,c])) (2*N+3) (2*N+2) ↔
      b=true ∧ c=true ∧ Reach (RA N S a) (2*N+1) (2*N) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · cases hb : b
      · have := reach_isolated (succ_x_isolated a b c hS hb) h; omega
      · rfl
    · cases hc : c
      · have := reach_isolated (succ_y_isolated a b c hS hc)
          (reach_symm (hadj_symm (N+1) (S++[a,b,c])) h); omega
      · rfl
    · have := reach_image (proj N) (succ_proj a b c hS) h
      simpa [proj] using this
  · rintro ⟨hb,hc,h⟩
    have h1 : Reach (HAdj (N+1) (S++[a,b,c])) (2*N+3) (2*N+1) :=
      reach_single ((hadj_succ a b c hS _ _).mpr (Or.inr (Or.inr (Or.inr ⟨hc,Or.inr ⟨rfl,rfl⟩⟩))))
    have h2 := (succ_reach_old a b c hS (f:=2*N+1) (g:=2*N) (by omega) (by omega)).mpr h
    have h3 : Reach (HAdj (N+1) (S++[a,b,c])) (2*N) (2*N+2) :=
      reach_single ((hadj_succ a b c hS _ _).mpr (Or.inr (Or.inr (Or.inl ⟨hb,Or.inl ⟨rfl,rfl⟩⟩))))
    exact reach_trans h1 (reach_trans h2 h3)

end Succ


/-- Dual state "connected": every face of `H_N` reaches the left frontier. -/
def DCt (N : Nat) (S : List Bool) : Prop := ∀f, f≤2*N+1 → HR N S f (2*N)

/-- Dual state "split": every face reaches one frontier face, and the two
frontier faces are not joined. -/
def DSt (N : Nat) (S : List Bool) : Prop :=
  (∀f, f≤2*N+1 → HR N S f (2*N) ∨ HR N S f (2*N+1)) ∧ ¬HR N S (2*N) (2*N+1)

section RA
variable {N : Nat} {S : List Bool}

theorem ra_false {f g : Nat} : Reach (RA N S false) f g ↔ HR N S f g := by
  constructor
  · intro h; refine reach_mono ?_ h; rintro u v (h|⟨h,_⟩)
    · exact h
    · exact absurd h (by decide)
  · exact reach_mono (fun u v h => Or.inl h)

theorem ra_true_exit {f g : Nat} (h : Reach (RA N S true) f g) :
    HR N S f g ∨ HR N S f (2*N) ∨ HR N S f (2*N+1) := by
  have := reach_first_exit (B:=HAdj N S) (P:=fun t => t=2*N ∨ t=2*N+1) (by
    rintro u v (h|⟨_,hj⟩)
    · exact Or.inl h
    · right; unfold Joins at hj; omega) h
  rcases this with h|⟨t,ht,hr⟩
  · exact Or.inl h
  · rcases ht with rfl|rfl
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hr)

theorem ra_true_rung : RA N S true (2*N+1) (2*N) ∧ RA N S true (2*N) (2*N+1) :=
  ⟨Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩,Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩⟩

theorem ra_true_tl {f : Nat} :
    Reach (RA N S true) f (2*N) ↔ HR N S f (2*N) ∨ HR N S f (2*N+1) := by
  constructor
  · intro h; rcases ra_true_exit h with h|h|h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact reach_mono (fun u v h => Or.inl h) h
    · exact .step (reach_mono (fun u v h => Or.inl h) h) ra_true_rung.1

theorem ra_true_tr {f : Nat} :
    Reach (RA N S true) f (2*N+1) ↔ HR N S f (2*N) ∨ HR N S f (2*N+1) := by
  constructor
  · intro h; rcases ra_true_exit h with h|h|h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact .step (reach_mono (fun u v h => Or.inl h) h) ra_true_rung.2
    · exact reach_mono (fun u v h => Or.inl h) h

theorem dct_tl_tr (h : DCt N S) : HR N S (2*N) (2*N+1) :=
  reach_symm (hadj_symm N S) (h (2*N+1) (by omega))

theorem all_tl_iff (a : Bool) :
    (∀f, f≤2*N+1 → Reach (RA N S a) f (2*N)) ↔ DCt N S ∨ (a=true ∧ DSt N S) := by
  cases a with
  | false =>
    simp only [ra_false]; constructor
    · intro h; exact Or.inl h
    · rintro (h|⟨h,_⟩)
      · exact h
      · exact absurd h (by decide)
  | true =>
    simp only [ra_true_tl]; constructor
    · intro h
      by_cases hc : HR N S (2*N) (2*N+1)
      · left; intro f hf; rcases h f hf with h|h
        · exact h
        · exact reach_trans h (reach_symm (hadj_symm N S) hc)
      · exact Or.inr ⟨by simp,h,hc⟩
    · rintro (h|⟨_,h,_⟩)
      · intro f hf; exact Or.inl (h f hf)
      · exact h

theorem all_tr_iff (a : Bool) :
    (∀f, f≤2*N+1 → Reach (RA N S a) f (2*N+1)) ↔ DCt N S ∨ (a=true ∧ DSt N S) := by
  cases a with
  | false =>
    simp only [ra_false]; constructor
    · intro h; left; intro f hf
      exact reach_trans (h f hf) (reach_symm (hadj_symm N S) (h (2*N) (by omega)))
    · rintro (h|⟨h,_⟩)
      · intro f hf; exact reach_trans (h f hf) (dct_tl_tr h)
      · exact absurd h (by decide)
  | true =>
    simp only [ra_true_tr]; constructor
    · intro h
      by_cases hc : HR N S (2*N) (2*N+1)
      · left; intro f hf; rcases h f hf with h|h
        · exact h
        · exact reach_trans h (reach_symm (hadj_symm N S) hc)
      · exact Or.inr ⟨by simp,h,hc⟩
    · rintro (h|⟨_,h,_⟩)
      · intro f hf; exact Or.inl (h f hf)
      · exact h

theorem ra_tr_tl (a : Bool) :
    Reach (RA N S a) (2*N+1) (2*N) ↔ a=true ∨ HR N S (2*N+1) (2*N) := by
  cases a with
  | false => simp only [ra_false]; simp
  | true =>
    constructor
    · intro _; exact Or.inl rfl
    · intro _; exact reach_single ra_true_rung.1

end RA

section Trans
variable {N : Nat} {S : List Bool} (a b c : Bool) (hS : S.length=3*N)
include hS

theorem dct_succ :
    DCt (N+1) (S++[a,b,c]) ↔ b=true ∧ c=true ∧ (DCt N S ∨ (a=true ∧ DSt N S)) := by
  have e1 : 2*(N+1)=2*N+2 := by omega
  have e2 : 2*(N+1)+1=2*N+3 := by omega
  have e3 : 2*N+2+1=2*N+3 := by omega
  unfold DCt; rw [e1,e3]
  constructor
  · intro h
    obtain ⟨hb,hc,_⟩ := (succ_reach_yx a b c hS).mp (h (2*N+3) (by omega))
    refine ⟨hb,hc,(all_tl_iff a).mp ?_⟩
    intro f hf; exact ((succ_reach_x a b c hS hf).mp (h f (by omega))).2
  · rintro ⟨hb,hc,hs⟩
    have hall := (all_tl_iff a).mpr hs
    intro f hf
    by_cases h1 : f≤2*N+1
    · exact (succ_reach_x a b c hS h1).mpr ⟨hb,hall f h1⟩
    · by_cases h2 : f=2*N+2
      · rw [h2]; exact .refl
      · have h3 : f=2*N+3 := by omega
        rw [h3]; exact (succ_reach_yx a b c hS).mpr ⟨hb,hc,hall (2*N+1) (by omega)⟩

theorem dst_succ :
    DSt (N+1) (S++[a,b,c]) ↔ (b=true ∧ c=true ∧ a=false ∧ DSt N S) ∨
      (b≠c ∧ (DCt N S ∨ (a=true ∧ DSt N S))) := by
  have e1 : 2*(N+1)=2*N+2 := by omega
  have e2 : 2*(N+1)+1=2*N+3 := by omega
  have hsy := hadj_symm (N+1) (S++[a,b,c])
  have hxy : HR (N+1) (S++[a,b,c]) (2*N+2) (2*N+3) ↔
      b=true ∧ c=true ∧ Reach (RA N S a) (2*N+1) (2*N) :=
    ⟨fun h => (succ_reach_yx a b c hS).mp (reach_symm hsy h),
     fun h => reach_symm hsy ((succ_reach_yx a b c hS).mpr h)⟩
  have hold : (∀f, f≤2*N+3 → HR (N+1) (S++[a,b,c]) f (2*N+2) ∨
      HR (N+1) (S++[a,b,c]) f (2*N+3)) ↔
      ∀f, f≤2*N+1 → (b=true ∧ Reach (RA N S a) f (2*N)) ∨
        (c=true ∧ Reach (RA N S a) f (2*N+1)) := by
    constructor
    · intro h f hf
      rcases h f (by omega) with h|h
      · exact Or.inl ((succ_reach_x a b c hS hf).mp h)
      · exact Or.inr ((succ_reach_y a b c hS hf).mp h)
    · intro h f hf
      by_cases h1 : f≤2*N+1
      · rcases h f h1 with h|h
        · exact Or.inl ((succ_reach_x a b c hS h1).mpr h)
        · exact Or.inr ((succ_reach_y a b c hS h1).mpr h)
      · by_cases h2 : f=2*N+2
        · rw [h2]; exact Or.inl .refl
        · have h3 : f=2*N+3 := by omega
          rw [h3]; exact Or.inr .refl
  have e3 : 2*N+2+1=2*N+3 := by omega
  unfold DSt; rw [e1,e3,hold,hxy]
  cases b <;> cases c
  · constructor
    · rintro ⟨h,_⟩
      rcases h 0 (by omega) with ⟨h,_⟩|⟨h,_⟩ <;> exact absurd h (by decide)
    · rintro (⟨h,_⟩|⟨h,_⟩)
      · exact absurd h (by decide)
      · exact absurd rfl h
  · constructor
    · rintro ⟨h,_⟩
      refine Or.inr ⟨by decide,(all_tr_iff a).mp ?_⟩
      intro f hf
      rcases h f hf with ⟨h,_⟩|⟨_,h⟩
      · exact absurd h (by decide)
      · exact h
    · rintro (⟨h,_⟩|⟨_,h⟩)
      · exact absurd h (by decide)
      · refine ⟨fun f hf => Or.inr ⟨rfl,(all_tr_iff a).mpr h f hf⟩,?_⟩
        rintro ⟨h,_⟩; exact absurd h (by decide)
  · constructor
    · rintro ⟨h,_⟩
      refine Or.inr ⟨by decide,(all_tl_iff a).mp ?_⟩
      intro f hf
      rcases h f hf with ⟨_,h⟩|⟨h,_⟩
      · exact h
      · exact absurd h (by decide)
    · rintro (⟨_,h,_⟩|⟨_,h⟩)
      · exact absurd h (by decide)
      · refine ⟨fun f hf => Or.inl ⟨rfl,(all_tl_iff a).mpr h f hf⟩,?_⟩
        rintro ⟨_,h,_⟩; exact absurd h (by decide)
  · constructor
    · rintro ⟨h,hn⟩
      have ha : a=false := by
        cases a with
        | false => rfl
        | true => exact absurd ⟨rfl,rfl,(ra_tr_tl true).mpr (Or.inl rfl)⟩ hn
      subst ha
      refine Or.inl ⟨rfl,rfl,rfl,fun f hf => ?_,fun hc => ?_⟩
      · rcases h f hf with ⟨_,h⟩|⟨_,h⟩
        · exact Or.inl (ra_false.mp h)
        · exact Or.inr (ra_false.mp h)
      · exact hn ⟨rfl,rfl,ra_false.mpr (reach_symm (hadj_symm N S) hc)⟩
    · rintro (⟨_,_,ha,hall,hn⟩|⟨h,_⟩)
      · subst ha
        refine ⟨fun f hf => ?_,?_⟩
        · rcases hall f hf with h|h
          · exact Or.inl ⟨rfl,ra_false.mpr h⟩
          · exact Or.inr ⟨rfl,ra_false.mpr h⟩
        · rintro ⟨_,_,h⟩; exact hn (reach_symm (hadj_symm N S) (ra_false.mp h))
      · exact absurd rfl h

end Trans


/-! ### The transfer automaton -/

/-- States of the source-patch transfer automaton: `sf` = split forest of the
open ladder (equivalently: three-root cut forest with attached frontier),
`ct` = connected tree (floating frontier), `dead`. -/
inductive St where
  | sf | ct | dead
  deriving DecidableEq, Repr

/-- One source: bits `(rung, left spoke, right spoke)`, `true` = retained. -/
def step : St → Bool → Bool → Bool → St
  | .sf, a, b, c => if (!a && b && c) || (a && (b != c)) then .sf else if a && b && c then .ct else .dead
  | .ct, a, b, c => if !a && (b != c) then .sf else if !a && b && c then .ct else .dead
  | .dead, _, _, _ => .dead

def runFrom : St → List Bool → St
  | s, a::b::c::rest => runFrom (step s a b c) rest
  | s, _ => s

/-- The automaton started in `sf` (the source-free root face `(0,1,2)`). -/
def run (S : List Bool) : St := runFrom .sf S

theorem runFrom_append (s : St) (N : Nat) (S t : List Bool) (hS : S.length=3*N) :
    runFrom s (S++t)=runFrom (runFrom s S) t := by
  induction N generalizing s S with
  | zero =>
    have : S=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ N ih =>
    match S, hS with
    | a::b::c::rest, hS =>
      simp only [List.cons_append,runFrom]
      exact ih _ rest (by simp at hS; omega)

theorem run_snoc {N : Nat} {S : List Bool} (a b c : Bool) (hS : S.length=3*N) :
    run (S++[a,b,c])=step (run S) a b c := by
  unfold run; rw [runFrom_append .sf N S _ hS]; rfl

theorem split_last {N : Nat} {S : List Bool} (h : S.length=3*(N+1)) :
    ∃T a b c, S=T++[a,b,c] ∧ T.length=3*N := by
  have hd : (S.drop (3*N)).length=3 := by simp; omega
  match hm : S.drop (3*N), hd with
  | [a,b,c], _ =>
    refine ⟨S.take (3*N),a,b,c,?_,by simp; omega⟩
    rw [←hm]; exact (List.take_append_drop _ _).symm

theorem count_true_snoc (S : List Bool) (a b c : Bool) :
    (S++[a,b,c]).count true=S.count true+a.toNat+b.toNat+c.toNat := by
  cases a <;> cases b <;> cases c <;> simp [List.count_append] <;> omega

theorem count_false_snoc (S : List Bool) (a b c : Bool) :
    (S++[a,b,c]).count false=S.count false+(!a).toNat+(!b).toNat+(!c).toNat := by
  cases a <;> cases b <;> cases c <;> simp [List.count_append] <;> omega

theorem hadj_zero (S : List Bool) (u v : Nat) : ¬HAdj 0 S u v := by
  rintro ⟨i,_,hi,_⟩; omega

theorem dst_zero : DSt 0 [] := by
  refine ⟨fun f hf => ?_,fun h => ?_⟩
  · by_cases h0 : f=0
    · subst h0; exact Or.inl .refl
    · have : f=1 := by omega
      subst this; exact Or.inr .refl
  · have := reach_isolated (hadj_zero [] · _) h; omega

theorem not_dct_zero : ¬DCt 0 [] := by
  intro h
  have := reach_isolated (hadj_zero [] · _) (h 1 (by omega)); omega

theorem dct_not_dst {N : Nat} {S : List Bool} (h : DCt N S) : ¬DSt N S :=
  fun hs => hs.2 (dct_tl_tr h)

/-- Lower bounds on retained hinges in the two live dual states. -/
theorem dual_lower_bounds (N : Nat) (S : List Bool) (hS : S.length=3*N) :
    (DCt N S → 2*N+1≤S.count true) ∧ (DSt N S → 2*N≤S.count true) := by
  induction N generalizing S with
  | zero =>
    have : S=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨fun h => absurd h not_dct_zero,fun _ => by simp⟩
  | succ N ih =>
    obtain ⟨T,a,b,c,rfl,hT⟩ := split_last hS
    have ih := ih T hT
    rw [count_true_snoc]
    constructor
    · intro h
      obtain ⟨hb,hc,h|⟨_,h⟩⟩ := (dct_succ a b c hT).mp h
      · have := ih.1 h; subst hb; subst hc; simp; omega
      · have := ih.2 h; subst hb; subst hc; cases a <;> simp at * <;> omega
    · intro h
      rcases (dst_succ a b c hT).mp h with ⟨hb,hc,_,h⟩|⟨hbc,h|⟨ha,h⟩⟩
      · have := ih.2 h; subst hb; subst hc; simp; omega
      · have := ih.1 h; cases a <;> cases b <;> cases c <;> simp at hbc ⊢ <;> omega
      · have := ih.2 h; subst ha; cases b <;> cases c <;> simp at hbc ⊢ <;> omega

/-- The dual states with exact hinge counts are exactly the automaton states. -/
theorem dual_run (N : Nat) (S : List Bool) (hS : S.length=3*N) :
    ((DSt N S ∧ S.count true=2*N) ↔ run S=.sf) ∧
    ((DCt N S ∧ S.count true=2*N+1) ↔ run S=.ct) := by
  induction N generalizing S with
  | zero =>
    have : S=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    refine ⟨⟨fun _ => rfl,fun _ => ⟨dst_zero,rfl⟩⟩,⟨fun h => absurd h.1 not_dct_zero,?_⟩⟩
    intro h; exact absurd h (by decide)
  | succ N ih =>
    obtain ⟨T,a,b,c,rfl,hT⟩ := split_last hS
    have ih := ih T hT
    have lb := dual_lower_bounds N T hT
    have hex : DCt N T → ¬DSt N T := dct_not_dst
    rw [dst_succ a b c hT,dct_succ a b c hT,count_true_snoc,run_snoc a b c hT]
    revert ih lb hex
    generalize run T=r
    generalize T.count true=n
    intro ih lb hex
    by_cases hs : DSt N T <;> by_cases hc : DCt N T <;> cases r <;> cases a <;> cases b <;>
      cases c <;> simp_all [step] <;> omega


/-! ### The actual source-patch dual graph -/

/-- Fold the right frontier `2N+1` of the open ladder onto the terminal face `2N`. -/
def top (N f : Nat) : Nat := if f=2*N+1 then 2*N else f

/-- Faces of the label `(i,k)` in the source patch with `N` sources: face `2i` is
`(A_{i-1},X0,A_i)` (`(X2,X0,A_0)` for `i=0`), face `2i+1` is `(X1,A_{i-1},A_i)`
(`(X1,X2,A_0)` for `i=0`), and face `2N` is the terminal face `(X0,X1,A_{N-1})`. -/
def patchEnds (N i k : Nat) : Nat × Nat := (top N (ladderEnds i k).1,top N (ladderEnds i k).2)

theorem patchEnds_explicit (N i k : Nat) (hi : i<N) :
    patchEnds N i k = if k=0 then (2*i,2*i+1) else if k=1 then (2*i,2*i+2)
      else (2*i+1,if i+1<N then 2*i+3 else 2*N) := by
  unfold patchEnds ladderEnds top
  repeat' split
  all_goals simp_all <;> omega

/-- Retained-hinge adjacency of the `2N+1` source-patch faces. -/
def GAdj (N : Nat) (S : List Bool) (f g : Nat) : Prop :=
  ∃i k, i<N ∧ k<3 ∧ bit S (3*i+k)=true ∧ Joins (patchEnds N i k) f g

theorem gadj_symm (N : Nat) (S : List Bool) : ∀u v, GAdj N S u v → GAdj N S v u := by
  rintro u v ⟨i,k,hi,hk,hb,hj⟩; exact ⟨i,k,hi,hk,hb,joins_symm hj⟩

/-- Lemma 3.5(i): the retained source-internal hinges form a spanning tree of
the `2N+1` source faces (exact edge count and connectivity). -/
def PatchTree (N : Nat) (S : List Bool) : Prop :=
  S.length=3*N ∧ S.count true=2*N ∧ ∀f, f≤2*N → Reach (GAdj N S) 0 f

theorem hadj_gadj (N : Nat) (S : List Bool) :
    ∀u v, HAdj N S u v → GAdj N S (top N u) (top N v) ∨ top N u=top N v := by
  rintro u v ⟨i,k,hi,hk,hb,hj⟩
  left; refine ⟨i,k,hi,hk,hb,?_⟩
  unfold patchEnds Joins at *
  rcases hj with ⟨h1,h2⟩|⟨h1,h2⟩
  · left; rw [h1,h2]; exact ⟨rfl,rfl⟩
  · right; rw [h1,h2]; exact ⟨rfl,rfl⟩

theorem top_le {N f : Nat} (hf : f≤2*N) : top N f=f := by unfold top; split <;> omega

theorem gconn_of_hall {N : Nat} {S : List Bool}
    (h : ∀f, f≤2*N+1 → HR N S f (2*N) ∨ HR N S f (2*N+1)) :
    ∀f, f≤2*N → Reach (GAdj N S) 0 f := by
  have hto : ∀f, f≤2*N → Reach (GAdj N S) f (2*N) := by
    intro f hf
    rcases h f (by omega) with h|h
    · have := reach_image (top N) (hadj_gadj N S) h
      rwa [top_le hf,top_le (by omega)] at this
    · have := reach_image (top N) (hadj_gadj N S) h
      rw [top_le hf] at this
      simpa [top] using this
  intro f hf
  exact reach_trans (hto 0 (by omega)) (reach_symm (gadj_symm N S) (hto f hf))

theorem hall_of_lift {N : Nat} {S : List Bool} {f : Nat} :
    ∀g, Reach (GAdj N S) (top N f) g → HR N S f g ∨ HR N S f (2*N) ∨ HR N S f (2*N+1) := by
  intro g hg
  induction hg with
  | refl =>
    by_cases h : f=2*N+1
    · exact Or.inr (Or.inr (by rw [h]; exact .refl))
    · left; rw [show top N f=f by unfold top; split <;> omega]; exact .refl
  | @step g h _ he ih =>
    rcases ih with ih|ih
    · obtain ⟨i,k,hi,hk,hb,hj⟩ := he
      have hedge : HAdj N S (ladderEnds i k).1 (ladderEnds i k).2 :=
        ⟨i,k,hi,hk,hb,Or.inl ⟨rfl,rfl⟩⟩
      have hedge' := hadj_symm N S _ _ hedge
      have hb1 := hadj_bound hedge
      unfold patchEnds Joins at hj
      rcases hj with ⟨h1,h2⟩|⟨h1,h2⟩
      · by_cases hu : (ladderEnds i k).1=2*N+1
        · rw [hu] at h1; simp [top] at h1; rw [←h1] at ih; exact Or.inr (Or.inl ih)
        · have hu' : (ladderEnds i k).1=g := by rw [←h1]; unfold top; split <;> omega
          rw [←hu'] at ih
          have hv := reach_trans ih (reach_single hedge)
          by_cases hv' : (ladderEnds i k).2=2*N+1
          · rw [hv'] at hv; exact Or.inr (Or.inr hv)
          · have : (ladderEnds i k).2=h := by rw [←h2]; unfold top; split <;> omega
            rw [this] at hv; exact Or.inl hv
      · by_cases hu : (ladderEnds i k).2=2*N+1
        · rw [hu] at h2; simp [top] at h2; rw [←h2] at ih; exact Or.inr (Or.inl ih)
        · have hu' : (ladderEnds i k).2=g := by rw [←h2]; unfold top; split <;> omega
          rw [←hu'] at ih
          have hv := reach_trans ih (reach_single hedge')
          by_cases hv' : (ladderEnds i k).1=2*N+1
          · rw [hv'] at hv; exact Or.inr (Or.inr hv)
          · have : (ladderEnds i k).1=h := by rw [←h1]; unfold top; split <;> omega
            rw [this] at hv; exact Or.inl hv
    · exact Or.inr ih

theorem hall_of_gconn {N : Nat} {S : List Bool} (h : ∀f, f≤2*N → Reach (GAdj N S) 0 f) :
    ∀f, f≤2*N+1 → HR N S f (2*N) ∨ HR N S f (2*N+1) := by
  intro f hf
  have h1 : top N f≤2*N := by unfold top; split <;> omega
  have hp := reach_trans (reach_symm (gadj_symm N S) (h _ h1)) (h (2*N) (by omega))
  rcases hall_of_lift _ hp with h|h|h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

/-- The actual source-patch spanning trees are exactly the split dual state with
`2N` retained hinges. -/
theorem patchTree_iff_dual (N : Nat) (S : List Bool) (hS : S.length=3*N) :
    PatchTree N S ↔ DSt N S ∧ S.count true=2*N := by
  constructor
  · rintro ⟨_,hc,hg⟩
    have hall := hall_of_gconn hg
    refine ⟨⟨hall,fun hlr => ?_⟩,hc⟩
    have hct : DCt N S := by
      intro f hf
      rcases hall f hf with h|h
      · exact h
      · exact reach_trans h (reach_symm (hadj_symm N S) hlr)
    have := (dual_lower_bounds N S hS).1 hct; omega
  · rintro ⟨⟨hall,_⟩,hc⟩
    exact ⟨hS,hc,gconn_of_hall hall⟩

/-- **Decidable characterization of source-patch spanning trees, for every `N`.** -/
theorem patchTree_iff_run (N : Nat) (S : List Bool) (hS : S.length=3*N) :
    PatchTree N S ↔ run S=.sf := by
  rw [patchTree_iff_dual N S hS]; exact (dual_run N S hS).1

end ConvexUnfolding.SectionG.SourcePatchDual

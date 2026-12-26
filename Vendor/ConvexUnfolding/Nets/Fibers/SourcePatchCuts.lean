module

public import ConvexUnfolding.Nets.Fibers.SourcePatchDual

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Three-root cut forests of the source patch, and Lemma 3.5 for every `N`

Primal side of the source patch of the design notes (addendum,
Gap C): vertices `X0,X1,X2` are `0,1,2`, the source `A_i` is `3+i`, and a label
with bit `false` is a cut edge. `ThreeRootCut N S` says the cut labels form a
forest with `N` edges whose three components each contain exactly one root,
stated as: `N` cut labels, every source joined to some root, no two roots joined
(acyclicity then follows from the count, and is not used separately).

Proved here for every `N`, by induction on the source chain:

* `primal_run`: the primal states (with exact cut counts) are exactly the states
  of the transfer automaton of `ConvexUnfolding.Nets.Fibers.SourcePatchDual`;
* `source_patch_duality` (**Lemma 3.5**): `PatchTree N S ↔ ThreeRootCut N S`;
* owner words: existence and uniqueness under `ThreeRootCut`
  (`ownerWord_exists`, `ownerWord_unique`) and **Lemma 3.6.2**
  (`cut_respects_owner`: every cut label joins vertices with one owner root).

-/

@[expose] public section

namespace ConvexUnfolding.SectionG.SourcePatchCuts

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
  ConvexUnfolding.SectionG.SourcePatchDual

/-- Primal endpoints of label `3i+k`: roots `X0,X1,X2` are `0,1,2` and the source
`A_i` is `3+i`; the rung joins `2+i` (that is `X2` for `i=0`, `A_{i-1}` otherwise). -/
def primEnds (i k : Nat) : Nat × Nat :=
  if k=0 then (2+i,3+i) else if k=1 then (0,3+i) else (1,3+i)

/-- Cut-edge adjacency: a label is a primal edge when its bit is `false`. -/
def PAdj (N : Nat) (S : List Bool) (p q : Nat) : Prop :=
  ∃i k, i<N ∧ k<3 ∧ bit S (3*i+k)=false ∧ Joins (primEnds i k) p q

abbrev PR (N : Nat) (S : List Bool) := Reach (PAdj N S)

theorem padj_symm (N : Nat) (S : List Bool) : ∀u v, PAdj N S u v → PAdj N S v u := by
  rintro u v ⟨i,k,hi,hk,hb,hj⟩; exact ⟨i,k,hi,hk,hb,joins_symm hj⟩

theorem padj_bound {N : Nat} {S : List Bool} {u v : Nat} (h : PAdj N S u v) :
    u<3+N ∧ v<3+N := by
  obtain ⟨i,k,hi,hk,_,hj⟩ := h
  unfold Joins primEnds at hj
  split at hj <;> (try split at hj) <;> simp at hj <;> omega

theorem padj_zero (S : List Bool) (u v : Nat) : ¬PAdj 0 S u v := by
  rintro ⟨i,_,hi,_⟩; omega

theorem padj_succ {N : Nat} {S : List Bool} (a b c : Bool) (hS : S.length=3*N) (p q : Nat) :
    PAdj (N+1) (S++[a,b,c]) p q ↔ PAdj N S p q ∨ (a=false ∧ Joins (2+N,3+N) p q) ∨
      (b=false ∧ Joins (0,3+N) p q) ∨ (c=false ∧ Joins (1,3+N) p q) := by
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
      · exact Or.inr (Or.inl ⟨by simpa using hb,by simpa [primEnds] using hj⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by simpa using hb,by simpa [primEnds] using hj⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by simpa using hb,by simpa [primEnds] using hj⟩))
  · rintro (⟨i,k,hi,hk,hb,hj⟩|⟨ha,hj⟩|⟨hb,hj⟩|⟨hc,hj⟩)
    · exact ⟨i,k,by omega,hk,by rw [bit_append_lt hS (by omega)]; exact hb,hj⟩
    · exact ⟨N,0,by omega,by omega,by rw [bit_append_at a b c hS 0]; simpa using ha,
        by simpa [primEnds] using hj⟩
    · exact ⟨N,1,by omega,by omega,by rw [bit_append_at a b c hS 1]; simpa using hb,
        by simpa [primEnds] using hj⟩
    · exact ⟨N,2,by omega,by omega,by rw [bit_append_at a b c hS 2]; simpa using hc,
        by simpa [primEnds] using hj⟩

/-- Primal state "attached": every vertex lies below a root and no two roots are
joined by cut edges. -/
def PA (N : Nat) (S : List Bool) : Prop :=
  (∀v, v<3+N → ∃c, c<3 ∧ PR N S c v) ∧ (∀c d, c<3 → d<3 → PR N S c d → c=d)

/-- Primal state "floating": the frontier vertex `2+N` lies below no root, every
other vertex lies below a root or the frontier, and the roots are separated. -/
def PF (N : Nat) (S : List Bool) : Prop :=
  (∀v, v<3+N → (∃c, c<3 ∧ PR N S c v) ∨ PR N S (2+N) v) ∧
  (∀c d, c<3 → d<3 → PR N S c d → c=d) ∧ (∀c, c<3 → ¬PR N S c (2+N))

/-- Lemma 3.5(ii): the cut set is a forest with `N` edges whose three components
each contain exactly one root (stated as: `N` cut edges, every source below a
root, roots pairwise separated; acyclicity follows from the count). -/
def ThreeRootCut (N : Nat) (S : List Bool) : Prop :=
  S.length=3*N ∧ S.count false=N ∧ (∀i, i<N → ∃c, c<3 ∧ PR N S c (3+i)) ∧
  (∀c d, c<3 → d<3 → PR N S c d → c=d)

/-- Collapse the new source `3+N` onto `w`. -/
def pp (N w u : Nat) : Nat := if u=3+N then w else u

theorem pp_old {N w u : Nat} (hu : u<3+N) : pp N w u=u := by unfold pp; split <;> omega
theorem pp_new (N w : Nat) : pp N w (3+N)=w := by simp [pp]

/-- `P_N` with the images of the new cut edges after collapsing `3+N` onto `w`. -/
def PX (N : Nat) (S : List Bool) (w : Nat) (a b c : Bool) (u v : Nat) : Prop :=
  PAdj N S u v ∨ (a=false ∧ Joins (w,2+N) u v) ∨ (b=false ∧ Joins (w,0) u v) ∨
    (c=false ∧ Joins (w,1) u v)

section Succ
variable {N : Nat} {S : List Bool} (a b c : Bool) (hS : S.length=3*N)
include hS

theorem succ_pp (w : Nat) : ∀u v, PAdj (N+1) (S++[a,b,c]) u v →
    PX N S w a b c (pp N w u) (pp N w v) ∨ pp N w u=pp N w v := by
  intro u v h
  left
  rcases (padj_succ a b c hS u v).mp h with h|⟨ha,hj⟩|⟨hb,hj⟩|⟨hc,hj⟩
  · have hb := padj_bound h
    left; rw [pp_old hb.1,pp_old hb.2]; exact h
  · right; left; refine ⟨ha,?_⟩; unfold Joins at hj ⊢; unfold pp
    repeat' split
    all_goals omega
  · right; right; left; refine ⟨hb,?_⟩; unfold Joins at hj ⊢; unfold pp
    repeat' split
    all_goals omega
  · right; right; right; refine ⟨hc,?_⟩; unfold Joins at hj ⊢; unfold pp
    repeat' split
    all_goals omega

theorem succ_proj_reach (w : Nat) {p q : Nat} (h : PR (N+1) (S++[a,b,c]) p q) :
    Reach (PX N S w a b c) (pp N w p) (pp N w q) := reach_image _ (succ_pp a b c hS w) h

theorem old_sub_succ : ∀u v, PAdj N S u v → PAdj (N+1) (S++[a,b,c]) u v :=
  fun u v h => (padj_succ a b c hS u v).mpr (Or.inl h)

theorem old_reach_succ {p q : Nat} (h : PR N S p q) : PR (N+1) (S++[a,b,c]) p q :=
  reach_mono (old_sub_succ a b c hS) h

theorem new_edge_a (ha : a=false) : PAdj (N+1) (S++[a,b,c]) (2+N) (3+N) :=
  (padj_succ a b c hS _ _).mpr (Or.inr (Or.inl ⟨ha,Or.inl ⟨rfl,rfl⟩⟩))
theorem new_edge_b (hb : b=false) : PAdj (N+1) (S++[a,b,c]) 0 (3+N) :=
  (padj_succ a b c hS _ _).mpr (Or.inr (Or.inr (Or.inl ⟨hb,Or.inl ⟨rfl,rfl⟩⟩)))
theorem new_edge_c (hc : c=false) : PAdj (N+1) (S++[a,b,c]) 1 (3+N) :=
  (padj_succ a b c hS _ _).mpr (Or.inr (Or.inr (Or.inr ⟨hc,Or.inl ⟨rfl,rfl⟩⟩)))

/-- When every new cut edge goes to `w`, collapsing gives a path of `P_N`. -/
theorem pendant_reach (w : Nat) (ha : a=false → 2+N=w) (hb : b=false → 0=w)
    (hc : c=false → 1=w) {p q : Nat} (h : PR (N+1) (S++[a,b,c]) p q) :
    PR N S (pp N w p) (pp N w q) := by
  refine reach_image id ?_ (succ_proj_reach a b c hS w h)
  rintro u v (h|⟨h1,hj⟩|⟨h1,hj⟩|⟨h1,hj⟩)
  · exact Or.inl h
  · have := ha h1; right; unfold Joins at hj; simp; omega
  · have := hb h1; right; unfold Joins at hj; simp; omega
  · have := hc h1; right; unfold Joins at hj; simp; omega

theorem new_isolated (ha : a=true) (hb : b=true) (hc : c=true) :
    ∀u, ¬PAdj (N+1) (S++[a,b,c]) u (3+N) := by
  intro u h
  rcases (padj_succ a b c hS u _).mp h with h|⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩
  · have := padj_bound h; omega
  · rw [ha] at h1; exact absurd h1 (by decide)
  · rw [hb] at h1; exact absurd h1 (by decide)
  · rw [hc] at h1; exact absurd h1 (by decide)

/-- Two new cut edges, to `w` and to `x`: collapsing onto `w` leaves one extra
edge `w -- x`, so a path either avoids it or passes `w` or `x`. -/
theorem two_reach (w x : Nat) (hw : w<3+N) (hx : x<3+N)
    (hext : ∀u v, PX N S w a b c u v → PAdj N S u v ∨ u=v ∨ Joins (w,x) u v)
    {p q : Nat} (hp : p<3+N) (hq : q<3+N) (h : PR (N+1) (S++[a,b,c]) p q) :
    PR N S p q ∨ PR N S p w ∨ PR N S p x := by
  have h1 := succ_proj_reach a b c hS w h
  rw [pp_old hp,pp_old hq] at h1
  have h2 : Reach (fun u v => PAdj N S u v ∨ Joins (w,x) u v) p q := by
    refine reach_image id ?_ h1
    intro u v h
    rcases hext u v h with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have h3 := reach_first_exit (B:=PAdj N S) (P:=fun t => t=w ∨ t=x) (by
    rintro u v (h|hj)
    · exact Or.inl h
    · right; unfold Joins at hj; omega) h2
  rcases h3 with h|⟨t,ht,hr⟩
  · exact Or.inl h
  · rcases ht with rfl|rfl
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hr)


theorem pf_raw (h : PF (N+1) (S++[a,b,c])) :
    b=true ∧ c=true ∧ ((a=true ∧ PA N S) ∨ (a=false ∧ PF N S)) := by
  obtain ⟨hall,hsep,hfl⟩ := h
  have e : 2+(N+1)=3+N := by omega
  rw [e] at hall hfl
  have hb : b=true := by
    cases hb : b
    · exact absurd (reach_single (new_edge_b a b c hS hb)) (hfl 0 (by omega))
    · rfl
  have hc : c=true := by
    cases hc : c
    · exact absurd (reach_single (new_edge_c a b c hS hc)) (hfl 1 (by omega))
    · rfl
  refine ⟨hb,hc,?_⟩
  cases ha : a
  · right; refine ⟨rfl,?_,?_,?_⟩
    · intro u hu
      have hpr : ∀{p q}, PR (N+1) (S++[a,b,c]) p q → PR N S (pp N (2+N) p) (pp N (2+N) q) :=
        fun h => pendant_reach a b c hS (2+N) (fun _ => rfl) (fun h => absurd (h.symm.trans hb) (by decide))
          (fun h => absurd (h.symm.trans hc) (by decide)) h
      rcases hall u (by omega) with ⟨d,hd,h⟩|h
      · have := hpr h; rw [pp_old (by omega),pp_old hu] at this; exact Or.inl ⟨d,hd,this⟩
      · have := hpr h; rw [pp_new,pp_old hu] at this; exact Or.inr this
    · intro d1 d2 h1 h2 h; exact hsep d1 d2 h1 h2 (old_reach_succ a b c hS h)
    · intro d hd h
      exact hfl d hd (.step (old_reach_succ a b c hS h) (new_edge_a a b c hS ha))
  · left; refine ⟨rfl,?_,?_⟩
    · intro u hu
      rcases hall u (by omega) with ⟨d,hd,h⟩|h
      · have := pendant_reach a b c hS 0 (fun h => absurd (h.symm.trans ha) (by decide))
          (fun h => absurd (h.symm.trans hb) (by decide)) (fun h => absurd (h.symm.trans hc) (by decide)) h
        rw [pp_old (by omega),pp_old hu] at this; exact ⟨d,hd,this⟩
      · have := reach_isolated (new_isolated a b c hS ha hb hc)
          (reach_symm (padj_symm (N+1) _) h); omega
    · intro d1 d2 h1 h2 h; exact hsep d1 d2 h1 h2 (old_reach_succ a b c hS h)

theorem pf_rev (hb : b=true) (hc : c=true)
    (h : (a=true ∧ PA N S) ∨ (a=false ∧ PF N S)) : PF (N+1) (S++[a,b,c]) := by
  have e : 2+(N+1)=3+N := by omega
  unfold PF; rw [e]
  rcases h with ⟨ha,hall,hsep⟩|⟨ha,hall,hsep,hfl⟩
  · have hpr : ∀{p q}, PR (N+1) (S++[a,b,c]) p q → PR N S (pp N 0 p) (pp N 0 q) :=
      fun h => pendant_reach a b c hS 0 (fun h => absurd (h.symm.trans ha) (by decide))
        (fun h => absurd (h.symm.trans hb) (by decide)) (fun h => absurd (h.symm.trans hc) (by decide)) h
    refine ⟨fun u hu => ?_,fun d1 d2 h1 h2 h => ?_,fun d hd h => ?_⟩
    · by_cases huv : u=3+N
      · rw [huv]; exact Or.inr .refl
      · obtain ⟨d,hd,h⟩ := hall u (by omega)
        exact Or.inl ⟨d,hd,old_reach_succ a b c hS h⟩
    · have := hpr h; rw [pp_old (by omega),pp_old (by omega)] at this; exact hsep d1 d2 h1 h2 this
    · have := reach_isolated (new_isolated a b c hS ha hb hc) h; omega
  · have hpr : ∀{p q}, PR (N+1) (S++[a,b,c]) p q → PR N S (pp N (2+N) p) (pp N (2+N) q) :=
      fun h => pendant_reach a b c hS (2+N) (fun _ => rfl)
        (fun h => absurd (h.symm.trans hb) (by decide)) (fun h => absurd (h.symm.trans hc) (by decide)) h
    have hvF : PR (N+1) (S++[a,b,c]) (3+N) (2+N) :=
      reach_single (padj_symm _ _ _ _ (new_edge_a a b c hS ha))
    refine ⟨fun u hu => ?_,fun d1 d2 h1 h2 h => ?_,fun d hd h => ?_⟩
    · by_cases huv : u=3+N
      · rw [huv]; exact Or.inr .refl
      · rcases hall u (by omega) with ⟨d,hd,h⟩|h
        · exact Or.inl ⟨d,hd,old_reach_succ a b c hS h⟩
        · exact Or.inr (reach_trans hvF (old_reach_succ a b c hS h))
    · have := hpr h; rw [pp_old (by omega),pp_old (by omega)] at this; exact hsep d1 d2 h1 h2 this
    · have := hpr h; rw [pp_old (by omega),pp_new] at this; exact hfl d hd this

/-- One new cut edge. -/
def J1 (a b c : Bool) : Prop := (a=false ∧ b=true ∧ c=true) ∨ (a=true ∧ b≠c)

theorem pa_raw (h : PA (N+1) (S++[a,b,c])) :
    (J1 a b c ∧ PA N S) ∨ (a=false ∧ b≠c ∧ (PA N S ∨ PF N S)) := by
  obtain ⟨hall,hsep⟩ := h
  have hsep' : ∀d1 d2, d1<3 → d2<3 → PR N S d1 d2 → d1=d2 :=
    fun d1 d2 h1 h2 h => hsep d1 d2 h1 h2 (old_reach_succ a b c hS h)
  -- the attachment of old vertices after collapsing onto a single neighbour `w`
  have one : ∀w, (a=false → 2+N=w) → (b=false → 0=w) → (c=false → 1=w) →
      ∀u, u<3+N → ∃d, d<3 ∧ PR N S d u := by
    intro w ha hb hc u hu
    obtain ⟨d,hd,h⟩ := hall u (by omega)
    have := pendant_reach a b c hS w ha hb hc h
    rw [pp_old (by omega),pp_old hu] at this; exact ⟨d,hd,this⟩
  -- two new cut edges from the frontier and the root `r`
  have two : ∀r, r<3 → (∀u v, PX N S (2+N) a b c u v → PAdj N S u v ∨ u=v ∨ Joins (2+N,r) u v) →
      PA N S ∨ PF N S := by
    intro r hr hext
    have key : ∀u, u<3+N → (∃d, d<3 ∧ PR N S d u) ∨ PR N S (2+N) u := by
      intro u hu
      obtain ⟨d,hd,h⟩ := hall u (by omega)
      rcases two_reach a b c hS (2+N) r (by omega) (by omega) hext hu (by omega)
        (reach_symm (padj_symm _ _) h) with h|h|h
      · exact Or.inl ⟨d,hd,reach_symm (padj_symm _ _) h⟩
      · exact Or.inr (reach_symm (padj_symm _ _) h)
      · exact Or.inl ⟨r,hr,reach_symm (padj_symm _ _) h⟩
    by_cases hF : ∃d, d<3 ∧ PR N S d (2+N)
    · left; refine ⟨fun u hu => ?_,hsep'⟩
      rcases key u hu with h|h
      · exact h
      · obtain ⟨d,hd,hdF⟩ := hF; exact ⟨d,hd,reach_trans hdF h⟩
    · right; exact ⟨key,hsep',fun d hd h => hF ⟨d,hd,h⟩⟩
  have hv := hall (3+N) (by omega)
  cases a <;> cases b <;> cases c
  · obtain ⟨d,hd,h⟩ := hv
    exfalso
    have h01 := reach_trans (reach_single (new_edge_b false false false hS rfl))
      (reach_single (padj_symm _ _ _ _ (new_edge_c false false false hS rfl)))
    exact absurd (hsep 0 1 (by omega) (by omega) h01) (by decide)
  · right; refine ⟨rfl,by decide,two 0 (by omega) ?_⟩
    rintro u v (h|⟨_,hj⟩|⟨_,hj⟩|⟨h1,_⟩)
    · exact Or.inl h
    · right; left; unfold Joins at hj; omega
    · right; right; exact joins_symm (by unfold Joins at hj ⊢; omega)
    · exact absurd h1 (by decide)
  · right; refine ⟨rfl,by decide,two 1 (by omega) ?_⟩
    rintro u v (h|⟨_,hj⟩|⟨h1,_⟩|⟨_,hj⟩)
    · exact Or.inl h
    · right; left; unfold Joins at hj; omega
    · exact absurd h1 (by decide)
    · right; right; exact joins_symm (by unfold Joins at hj ⊢; omega)
  · left; refine ⟨Or.inl ⟨rfl,rfl,rfl⟩,one (2+N) (fun _ => rfl) (by simp) (by simp),hsep'⟩
  · exfalso
    have h01 := reach_trans (reach_single (new_edge_b true false false hS rfl))
      (reach_single (padj_symm _ _ _ _ (new_edge_c true false false hS rfl)))
    exact absurd (hsep 0 1 (by omega) (by omega) h01) (by decide)
  · left; refine ⟨Or.inr ⟨rfl,by decide⟩,one 0 (by simp) (fun _ => rfl) (by simp),hsep'⟩
  · left; refine ⟨Or.inr ⟨rfl,by decide⟩,one 1 (by simp) (by simp) (fun _ => rfl),hsep'⟩
  · exfalso
    obtain ⟨d,hd,h⟩ := hv
    have := reach_isolated (new_isolated true true true hS rfl rfl rfl) h; omega

theorem pa_rev1 (hj : J1 a b c) (h : PA N S) : PA (N+1) (S++[a,b,c]) := by
  obtain ⟨hall,hsep⟩ := h
  -- the unique new cut neighbour `w` and an attaching root for it
  have main : ∀w, w<3+N → (a=false → 2+N=w) → (b=false → 0=w) → (c=false → 1=w) →
      PAdj (N+1) (S++[a,b,c]) w (3+N) → PA (N+1) (S++[a,b,c]) := by
    intro w hw ha hb hc hedge
    refine ⟨fun u hu => ?_,fun d1 d2 h1 h2 h => ?_⟩
    · by_cases huv : u=3+N
      · obtain ⟨d,hd,h⟩ := hall w hw
        rw [huv]; exact ⟨d,hd,.step (old_reach_succ a b c hS h) hedge⟩
      · obtain ⟨d,hd,h⟩ := hall u (by omega)
        exact ⟨d,hd,old_reach_succ a b c hS h⟩
    · have := pendant_reach a b c hS w ha hb hc h
      rw [pp_old (by omega),pp_old (by omega)] at this; exact hsep d1 d2 h1 h2 this
  rcases hj with ⟨ha,hb,hc⟩|⟨ha,hbc⟩
  · exact main (2+N) (by omega) (fun _ => rfl) (fun h => absurd (h.symm.trans hb) (by decide))
      (fun h => absurd (h.symm.trans hc) (by decide)) (new_edge_a a b c hS ha)
  · by_cases hb : b=false
    · have hc : c=true := by cases b <;> cases c <;> simp_all
      exact main 0 (by omega) (fun h => absurd (h.symm.trans ha) (by decide)) (fun _ => rfl)
        (fun h => absurd (h.symm.trans hc) (by decide)) (new_edge_b a b c hS hb)
    · have hb : b=true := by cases b <;> simp_all
      have hc : c=false := by cases b <;> cases c <;> simp_all
      exact main 1 (by omega) (fun h => absurd (h.symm.trans ha) (by decide))
        (fun h => absurd (h.symm.trans hb) (by decide)) (fun _ => rfl) (new_edge_c a b c hS hc)

theorem pa_rev2 (ha : a=false) (hbc : b≠c) (h : PF N S) : PA (N+1) (S++[a,b,c]) := by
  obtain ⟨hall,hsep,hfl⟩ := h
  have hvF : PR (N+1) (S++[a,b,c]) (3+N) (2+N) :=
    reach_single (padj_symm _ _ _ _ (new_edge_a a b c hS ha))
  have main : ∀r, r<3 → PAdj (N+1) (S++[a,b,c]) r (3+N) →
      (∀u v, PX N S (2+N) a b c u v → PAdj N S u v ∨ u=v ∨ Joins (2+N,r) u v) →
      PA (N+1) (S++[a,b,c]) := by
    intro r hr hedge hext
    refine ⟨fun u hu => ?_,fun d1 d2 h1 h2 h => ?_⟩
    · by_cases huv : u=3+N
      · rw [huv]; exact ⟨r,hr,reach_single hedge⟩
      · rcases hall u (by omega) with ⟨d,hd,h⟩|h
        · exact ⟨d,hd,old_reach_succ a b c hS h⟩
        · exact ⟨r,hr,.step .refl hedge |> fun h1 =>
            reach_trans h1 (reach_trans hvF (old_reach_succ a b c hS h))⟩
    · have side : ∀p q, p<3 → q<3 → PR (N+1) (S++[a,b,c]) p q → p=q ∨ p=r := by
        intro p q hp hq h
        rcases two_reach a b c hS (2+N) r (by omega) (by omega) hext (by omega) (by omega) h
          with h|h|h
        · exact Or.inl (hsep p q hp hq h)
        · exact absurd h (hfl p hp)
        · exact Or.inr (hsep p r hp hr h)
      rcases side d1 d2 h1 h2 h with e|e
      · exact e
      · rcases side d2 d1 h2 h1 (reach_symm (padj_symm _ _) h) with e'|e'
        · exact e'.symm
        · omega
  by_cases hb : b=false
  · have hc : c=true := by cases b <;> cases c <;> simp_all
    refine main 0 (by omega) (new_edge_b a b c hS hb) ?_
    rintro u v (h|⟨_,hj⟩|⟨_,hj⟩|⟨h1,_⟩)
    · exact Or.inl h
    · right; left; unfold Joins at hj; omega
    · right; right; exact hj
    · rw [hc] at h1; exact absurd h1 (by decide)
  · have hb : b=true := by cases b <;> simp_all
    have hc : c=false := by cases b <;> cases c <;> simp_all
    refine main 1 (by omega) (new_edge_c a b c hS hc) ?_
    rintro u v (h|⟨_,hj⟩|⟨h1,_⟩|⟨_,hj⟩)
    · exact Or.inl h
    · right; left; unfold Joins at hj; omega
    · rw [hb] at h1; exact absurd h1 (by decide)
    · right; right; exact hj

end Succ


theorem pa_zero : PA 0 [] :=
  ⟨fun v hv => ⟨v,by omega,.refl⟩,fun c d _ _ h => reach_isolated (padj_zero [] · _) h⟩

theorem not_pf_zero : ¬PF 0 [] := fun h => h.2.2 2 (by omega) .refl

theorem pa_not_pf {N : Nat} {S : List Bool} (h : PA N S) : ¬PF N S := by
  intro hf
  obtain ⟨d,hd,hr⟩ := h.1 (2+N) (by omega)
  exact hf.2.2 d hd hr

/-- Lower bounds on cut edges in the two live primal states. -/
theorem primal_lower_bounds (N : Nat) (S : List Bool) (hS : S.length=3*N) :
    (PA N S → N≤S.count false) ∧ (PF N S → N≤S.count false+1) := by
  induction N generalizing S with
  | zero => exact ⟨fun _ => by omega,fun _ => by omega⟩
  | succ N ih =>
    obtain ⟨T,a,b,c,rfl,hT⟩ := split_last hS
    have ih := ih T hT
    rw [count_false_snoc]
    constructor
    · intro h
      rcases pa_raw a b c hT h with ⟨hj,h⟩|⟨ha,hbc,h|h⟩
      · have := ih.1 h
        rcases hj with ⟨ha,hb,hc⟩|⟨ha,hbc⟩
        · subst ha hb hc; simp; omega
        · subst ha; cases b <;> cases c <;> simp at hbc ⊢ <;> omega
      · have := ih.1 h; subst ha; cases b <;> cases c <;> simp at hbc ⊢ <;> omega
      · have := ih.2 h; subst ha; cases b <;> cases c <;> simp at hbc ⊢ <;> omega
    · intro h
      obtain ⟨hb,hc,⟨ha,h⟩|⟨ha,h⟩⟩ := pf_raw a b c hT h
      · have := ih.1 h; subst ha hb hc; simp; omega
      · have := ih.2 h; subst ha hb hc; simp; omega

/-- The primal states with exact cut counts are exactly the automaton states. -/
theorem primal_run (N : Nat) (S : List Bool) (hS : S.length=3*N) :
    ((PA N S ∧ S.count false=N) ↔ run S=.sf) ∧
    ((PF N S ∧ S.count false+1=N) ↔ run S=.ct) := by
  induction N generalizing S with
  | zero =>
    have : S=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    refine ⟨⟨fun _ => rfl,fun _ => ⟨pa_zero,rfl⟩⟩,⟨fun h => absurd h.1 not_pf_zero,?_⟩⟩
    intro h; exact absurd h (by decide)
  | succ N ih =>
    obtain ⟨T,a,b,c,rfl,hT⟩ := split_last hS
    have ih := ih T hT
    have lb := primal_lower_bounds N T hT
    have hex : PA N T → ¬PF N T := pa_not_pf
    have r1 := pa_raw a b c hT
    have r2 := pf_raw a b c hT
    have v1 := pa_rev1 a b c hT
    have v2 := pa_rev2 a b c hT
    have v3 := pf_rev a b c hT
    rw [count_false_snoc,run_snoc a b c hT]
    revert ih lb hex r1 r2 v1 v2 v3
    generalize run T=r
    generalize T.count false=n
    unfold J1
    intro ih lb hex r1 r2 v1 v2 v3
    by_cases hs : PA N T <;> by_cases hc : PF N T <;>
      by_cases hs' : PA (N+1) (T++[a,b,c]) <;> by_cases hc' : PF (N+1) (T++[a,b,c]) <;>
      cases r <;> cases a <;> cases b <;> cases c <;> simp_all [step] <;> omega

theorem threeRootCut_iff_pa (N : Nat) (S : List Bool) (hS : S.length=3*N) :
    ThreeRootCut N S ↔ PA N S ∧ S.count false=N := by
  constructor
  · rintro ⟨_,hc,hall,hsep⟩
    refine ⟨⟨fun v hv => ?_,hsep⟩,hc⟩
    by_cases h3 : v<3
    · exact ⟨v,h3,.refl⟩
    · have := hall (v-3) (by omega); rwa [show 3+(v-3)=v by omega] at this
  · rintro ⟨⟨hall,hsep⟩,hc⟩
    exact ⟨hS,hc,fun i hi => hall (3+i) (by omega),hsep⟩

/-- **Lemma 3.5 for every `N`.** The retained source labels form a spanning tree
of the `2N+1` source faces iff the cut labels form a three-root forest. -/
theorem source_patch_duality (N : Nat) (S : List Bool) (hS : S.length=3*N) :
    PatchTree N S ↔ ThreeRootCut N S := by
  rw [patchTree_iff_run N S hS,threeRootCut_iff_pa N S hS]
  exact (primal_run N S hS).1.symm

theorem threeRootCut_iff_run (N : Nat) (S : List Bool) (hS : S.length=3*N) :
    ThreeRootCut N S ↔ run S=.sf := by
  rw [threeRootCut_iff_pa N S hS]; exact (primal_run N S hS).1

/-! ### Owner words (Lemma 3.5, last sentence, and Lemma 3.6 items 1-2) -/

/-- `o` assigns to every source `A_i` the root of its cut component. -/
def IsOwnerWord (N : Nat) (S : List Bool) (o : List Nat) : Prop :=
  o.length=N ∧ ∀i, i<N → o.getD i 0<3 ∧ PR N S (o.getD i 0) (3+i)

/-- Root label of a primal vertex under an owner word. -/
def ownerLabel (o : List Nat) (u : Nat) : Nat := if u<3 then u else o.getD (u-3) 0

theorem ownerWord_exists {N : Nat} {S : List Bool} (h : ThreeRootCut N S) :
    ∃o, IsOwnerWord N S o := by
  classical
  have hc : ∀i : Fin N, ∃c, c<3 ∧ PR N S c (3+i.val) := fun i => h.2.2.1 i.val i.isLt
  refine ⟨List.ofFn (fun i : Fin N => Classical.choose (hc i)),by simp,fun i hi => ?_⟩
  have e : (List.ofFn (fun i : Fin N => Classical.choose (hc i))).getD i 0 =
      Classical.choose (hc ⟨i,hi⟩) := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [e]; exact Classical.choose_spec (hc ⟨i,hi⟩)

theorem ownerWord_unique {N : Nat} {S : List Bool} (h : ThreeRootCut N S) {o o' : List Nat}
    (ho : IsOwnerWord N S o) (ho' : IsOwnerWord N S o') : o=o' := by
  apply List.ext_getElem (ho.1.trans ho'.1.symm)
  intro i hi hi'
  have hiN : i<N := ho.1 ▸ hi
  obtain ⟨h1,r1⟩ := ho.2 i hiN
  obtain ⟨h2,r2⟩ := ho'.2 i hiN
  have := h.2.2.2 _ _ h1 h2 (reach_trans r1 (reach_symm (padj_symm N S) r2))
  simpa [List.getD_eq_getElem?_getD, hi, hi'] using this

theorem ownerLabel_reach {N : Nat} {S : List Bool} {o : List Nat} (ho : IsOwnerWord N S o)
    {u : Nat} (hu : u<3+N) : ownerLabel o u<3 ∧ PR N S (ownerLabel o u) u := by
  by_cases h3 : u<3
  · have e : ownerLabel o u=u := by simp [ownerLabel,h3]
    rw [e]; exact ⟨h3,.refl⟩
  · have e : ownerLabel o u=o.getD (u-3) 0 := by simp [ownerLabel,h3]
    rw [e]
    have := ho.2 (u-3) (by omega); rwa [show 3+(u-3)=u by omega] at this

/-- **Lemma 3.6.2.** Every cut label joins two vertices with the same owner root. -/
theorem cut_respects_owner {N : Nat} {S : List Bool} (h : ThreeRootCut N S) {o : List Nat}
    (ho : IsOwnerWord N S o) {u v : Nat} (he : PAdj N S u v) : ownerLabel o u=ownerLabel o v := by
  have hb := padj_bound he
  obtain ⟨hu3,hu⟩ := ownerLabel_reach ho hb.1
  obtain ⟨hv3,hv⟩ := ownerLabel_reach ho hb.2
  exact h.2.2.2 _ _ hu3 hv3 (reach_trans (.step hu he) (reach_symm (padj_symm N S) hv))

/-- A cut label of the actual source mask, as a primal edge. -/
theorem cut_label_edge {N : Nat} {S : List Bool} {i k : Nat} (hi : i<N) (hk : k<3)
    (hb : bit S (3*i+k)=false) : PAdj N S (primEnds i k).1 (primEnds i k).2 :=
  ⟨i,k,hi,hk,hb,Or.inl ⟨rfl,rfl⟩⟩

end ConvexUnfolding.SectionG.SourcePatchCuts

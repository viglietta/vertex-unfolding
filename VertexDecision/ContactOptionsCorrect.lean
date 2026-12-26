import VertexDecision.ContactOptionsFormula

noncomputable section
namespace VertexDecision.ContactOptions.Printer
open Flare StrictTree ETR

variable {F V : Type} {u : F → V → Prop} {z : F → V → V2}

theorem feasible_pin {i j : F} {v : V} (l : Link u z i j v) :
    Feasible u z (.inr (.inr (i,j,v))) ∧ Feasible u z (.inr (.inr (j,i,v))) ↔
    PinTest (rest u z i v) (rest u z j v) (z i v) := by
  obtain ⟨a,b,e⟩ := l
  simp only [Feasible,pair,split_corner u z a,split_corner u z b,← e,PinTest]

theorem feasible_iff (points tree : Bool) :
    (∃ r b, Raw u z r b points tree (Feasible u z)) ↔ VertexTests u z ∧ Checks points tree u z := by
  have pins :
      (∀ i j, i ≠ j → Feasible u z (.inl (i,j)) ∨
        ∃ v, Link u z i j v ∧ Feasible u z (.inr (.inr (i,j,v))) ∧
          Feasible u z (.inr (.inr (j,i,v)))) ↔ PointTests u z := by
    refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
    refine or_congr Iff.rfl (exists_congr fun v => and_congr_right ?_)
    exact feasible_pin
  constructor
  · rintro ⟨r,b,v,p,t⟩
    refine ⟨v,fun h => pins.mp (p h),?_⟩
    intro h
    obtain ⟨root,cert⟩ := t h
    exact ⟨root,r,b,cert⟩
  rintro ⟨v,p,t⟩
  by_cases h : tree = true
  · obtain ⟨root,r,b,cert⟩ := t h
    exact ⟨r,b,v,fun g => pins.mpr (p g),fun _ => ⟨root,cert⟩⟩
  exact ⟨0,0,v,fun g => pins.mpr (p g),fun bad => (h bad).elim⟩

def extend (y : Names F V → ℝ) (r : F → ℝ) (b : F → F → ℝ)
    (n : Slot F V → V2) (t : Slot F V → ℝ) : Vars F V → ℝ
  | .inl x => y x
  | .inr (.inl i) => r i
  | .inr (.inr (.inl (i,j))) => b i j
  | .inr (.inr (.inr (s,k))) => if k = 0 then (n s).1 else if k = 1 then (n s).2 else t s

variable [DecidableEq F] [DecidableEq V] (fs : List F) (vs : F → List V)
  (full : ∀ i, i ∈ fs)

include full in
theorem extra_iff (y : Names F V → ℝ) (points tree : Bool) :
    (∃ w : Vars F V → ℝ, w ∘ Sum.inl = y ∧ (extra fs vs points tree).eval w) ↔
      VertexTests (uses vs) (g y) ∧ Checks points tree (uses vs) (g y) := by
  rw [← feasible_iff]
  constructor
  · rintro ⟨w,rfl,h⟩
    refine ⟨level w,mark w,raw_mono ?_ ((eval_extra fs vs w full points tree).mp h)⟩
    intro s ok
    exact ⟨normal w s,bound w s,(eval_slot vs w s).mp ok⟩
  rintro ⟨r,b,h⟩
  have pick (s : Slot F V) : ∃ n t, Feasible (uses vs) (g y) s →
      Holds (pair (uses vs) (g y) s) n t := by
    by_cases e : Feasible (uses vs) (g y) s
    · obtain ⟨n,t,h⟩ := e
      exact ⟨n,t,fun _ => h⟩
    exact ⟨0,0,fun bad => (e bad).elim⟩
  choose n t ok using pick
  let w := extend y r b n t
  refine ⟨w,rfl,(eval_extra fs vs w full points tree).mpr (raw_mono ?_ h)⟩
  intro s f
  exact (eval_slot vs w s).mpr (ok s f)

variable (pos : V → Point) (root : F)

include full in
theorem build_iff (points tree : Bool) (more : (F → V → V2) → Prop) :
    (∃ w, (build fs vs pos root points tree).eval w ∧ more (coords w)) ↔
    ∃ z r, Conditions (spatial ∘ pos) (uses vs) root z r ∧
      VertexTests (uses vs) z ∧ more z ∧ Checks points tree (uses vs) z := by
  constructor
  · rintro ⟨w,h,m⟩
    rw [build,Formula.eval,Formula.eval_mapVars,compile_spec vs _ fs full] at h
    obtain ⟨⟨a,sep,par⟩,rest⟩ := h
    have v := (extra_iff fs vs full (w ∘ Sum.inl) points tree).mp ⟨w,rfl,rest⟩
    exact ⟨coords w,_,⟨a,fun i j ne => (pass_iff _ _).mp ⟨_,_,sep i j ne⟩,par⟩,v.1,m,v.2⟩
  rintro ⟨z,r,⟨a,sep,par⟩,v,m,c⟩
  have pick (i j : F) : ∃ n t, i ≠ j →
      Pass n t (VertexDecision.corners (uses vs) z i) (VertexDecision.corners (uses vs) z j) := by
    by_cases ne : i ≠ j
    · obtain ⟨n,t,e⟩ := (pass_iff _ _).mpr (sep i j ne)
      exact ⟨n,t,fun _ => e⟩
    exact ⟨0,0,fun e => (ne e).elim⟩
  choose n t ok using pick
  let y : Names F V → ℝ
    | .inl (i,v,false) => (z i v).1
    | .inl (i,v,true) => (z i v).2
    | .inr (.inl i) => r i
    | .inr (.inr (i,j,k)) =>
      if k = 0 then (n i j).1 else if k = 1 then (n i j).2 else t i j
  obtain ⟨w,e,h⟩ := (extra_iff fs vs full y points tree).mpr ⟨v,c⟩
  refine ⟨w,?_,?_⟩
  · rw [build,Formula.eval,Formula.eval_mapVars,e,compile_spec vs _ fs full]
    exact ⟨⟨a,ok,par⟩,h⟩
  rw [coords,e]
  exact m

include full in
theorem correct [Fintype F] [Finite V] (inj : Function.Injective (spatial ∘ pos))
    (points tree : Bool) (more : (F → V → V2) → Prop) :
    (∃ w, (build fs vs pos root points tree).eval w ∧ more (coords w)) ↔
      ContactOptions.Opens (spatial ∘ pos) (uses vs) points tree more :=
  (build_iff fs vs full pos root points tree more).trans (opens_iff inj root points tree more).symm

end VertexDecision.ContactOptions.Printer

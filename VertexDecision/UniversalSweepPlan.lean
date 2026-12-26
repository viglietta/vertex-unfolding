import VertexDecision.UniversalSweepAssemble

noncomputable section
namespace VertexDecision.Universal.Travel
open Flare Tilt Cap Relation Decor
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

structure Profile (xs : List V2) where
  width : ℝ
  limit : V2 → ℝ
  own : ∀ x ∈ Lock.Plate.corners xs, limit x ≤ width
  choice : ∃ f, PatternFit xs 1 width limit f

def Profile.can {xs : List V2} (s : Profile xs) (y : V2) :=
  ∃ f, PatternFit xs 1 s.width s.limit f ∧ First xs f y

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {L : ℚ}

structure Plan (r : Rims flip) (L : ℚ) where
  localFit : ∀ i, Profile (r.rim i)
  pin : ∀ k ∈ D.pins,
    (localFit k.src).limit (r.old k.src k.left) ≤ (localFit k.dst).width ∧
    (localFit k.dst).limit (r.old k.dst k.right) ≤ (localFit k.src).width
  socket : ∀ z j, (localFit (main flip z false)).limit (r.side z j) ≤ Stock.RowAxis.width L
  back : ∀ z, Stock.RowAxis.width L ≤ (localFit (main flip z false)).width

variable {r : Rims flip}

def Via (D : Board F) (can : F → XY → Prop) (i j : F) :=
  ∃ k ∈ D.pins, (k.src = i ∧ k.dst = j ∧ can k.dst k.right) ∨
                (k.dst = i ∧ k.src = j ∧ can k.src k.left)

namespace Plan
variable (p : Plan r L) (c : Exclusive.Clear D.pins)

def enter (i : F) (x : XY) := (p.localFit i).can (r.old i x)

theorem choose {i j : F} (e : Via D p.enter i j) :
    ∃ f, PatternFit (r.rim j) 1 (p.localFit j).width (p.localFit j).limit f ∧
      ∀ g : F → V2 → P2, g j = f → Entry D.graph r.rim (tiePoint (r.base c)) g i j := by
  obtain ⟨k,h,q⟩ := e
  obtain ⟨t,rfl⟩ := List.mem_iff_get.mp h
  rcases q with ⟨rfl,rfl,f,b,w⟩|⟨rfl,rfl,f,b,w⟩
  · refine ⟨f,b,fun g a => ⟨t,.inl ⟨rfl,rfl,?_⟩⟩⟩
    rw [a]
    exact w
  refine ⟨f,b,fun g a => ⟨t,.inr ⟨rfl,rfl,?_⟩⟩⟩
  rw [a]
  exact w

theorem orient {root : F} (path : ∀ i, ReflTransGen (Via D p.enter) root i) :
    ∃ s : Drawing (r.base c) L, s.Reached root ∧
      s.w = (fun i => (p.localFit i).width) ∧ s.b = (fun i => (p.localFit i).limit) := by
  have reach (y : F) : ∃ n, Steps (Via D p.enter) root y n := by
    induction path y with
    | refl => exact ⟨0,.start⟩
    | tail _ e ih =>
      obtain ⟨n,g⟩ := ih
      exact ⟨_,g.step e⟩
  let h (y : F) := Nat.find (reach y)
  have next (j : F) :
      ∃ f, PatternFit (r.rim j) 1 (p.localFit j).width (p.localFit j).limit f ∧
        ∀ g : F → V2 → P2, g j = f → j = root ∨ ∃ i, h i < h j ∧
          Entry D.graph r.rim (tiePoint (r.base c)) g i j := by
    have prev : Steps (Via D p.enter) root j (h j) := Nat.find_spec (reach j)
    generalize k : h j = n at prev ⊢
    cases prev with
    | start =>
      obtain ⟨f,a⟩ := (p.localFit root).choice
      exact ⟨f,a,fun _ _ => .inl rfl⟩
    | @step i _ d prev v =>
      obtain ⟨f,g,t⟩ := p.choose c v
      exact ⟨f,g,fun w a => .inr ⟨i,Nat.lt_succ_of_le (Nat.find_min' (reach i) prev),t w a⟩⟩
  choose f e u using next
  let s : Drawing (r.base c) L :=
    ⟨f,fun i => (p.localFit i).width,fun i => (p.localFit i).limit,e,
     fun i => (p.localFit i).own,fun k => (p.pin _ (List.get_mem _ k)).1,
     fun k => (p.pin _ (List.get_mem _ k)).2,p.socket,p.back⟩
  refine ⟨s,?_,rfl,rfl⟩
  intro j
  generalize a : h j = n
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    rcases u j f rfl with rfl|⟨i,l,g⟩
    · exact .refl
    exact (ih _ (l.trans_eq a) _ rfl).tail g

end Plan
end VertexDecision.Universal.Travel

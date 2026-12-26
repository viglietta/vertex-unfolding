import VertexDecision.TrialWall

namespace VertexDecision.DiskSection.Alg
open Flare Flare.Sections DiskMap

abbrev Rows := List (List P)
variable {I : Type} {w : I → V3 → Prop} {rows : Rows}

structure Covers (rows : Rows) (w : I → V3 → Prop) : Prop where
  lists : ∀ i, ∃ xs ∈ rows, presents xs (w i)
  only : ∀ xs ∈ rows, ∃ i, presents xs (w i)

theorem embed_injective : Function.Injective embed := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ e
  simpa [embed] using e

def pickRow (rows : Rows) (x y : P) : List P :=
  choose [] rows (fun xs => decide (x ∈ xs ∧ y ∈ xs))

theorem Covers.picked (h : Covers rows w) {x y : P} {i : I} (a : w i (embed x))
    (b : w i (embed y)) (only : ∀ j, w j (embed x) ∧ w j (embed y) → j = i) :
    presents (pickRow rows x y) (w i) := by
  let test (xs : List P) := decide (x ∈ xs ∧ y ∈ xs)
  obtain ⟨xs,hxs,g⟩ := h.lists i
  obtain ⟨u,hu,e⟩ := (g _).mp a
  obtain ⟨v,hv,r⟩ := (g _).mp b
  have k : test xs = true :=
    decide_eq_true ⟨embed_injective e ▸ hu,embed_injective r ▸ hv⟩
  unfold pickRow choose
  cases eq : rows.find? test with
  | none => exact (List.find?_eq_none.mp eq _ hxs k).elim
  | some z =>
    obtain ⟨j,f⟩ := h.only z (List.mem_of_find?_eq_some eq)
    have t : x ∈ z ∧ y ∈ z := of_decide_eq_true (show test z = true from List.find?_some eq)
    have ji := only j ⟨(f _).mpr ⟨x,t.1,rfl⟩,(f _).mpr ⟨y,t.2,rfl⟩⟩
    subst j
    exact f

namespace Frame
variable {z : Frame} {c : Chart}

def sideRows (z : Frame) (rows : Rows) (i : Index) :=
  pickRow rows (output (z.origin i)) (output (z.origin (next i)))

noncomputable def sidePlane (z : Frame) (rows : Rows) (i : Index) :=
  supporting (z.origin i) (z.origin (next i)) (z.sideRows rows i)

def seamOk (z : Frame) (rows : Rows) (j : Fin 4) : Bool :=
  (List.finRange 3).all (fun r =>
    let i := Chart.seamIndex r
    (detect (z.origin i) (z.origin (next i)) (z.sideRows rows i) (z.panel j i 1)).nz)

def seam (z : Frame) (rows : Rows) : Fin 4 := first (z.seamOk rows)

theorem Matches.seam_iff (a : z.Matches c) (j : Fin 4) :
    z.seamOk rows j = true ↔ ∀ i, changing i →
      (z.sidePlane rows i).atPt ((c.vary (c.trial z.q j)).point 1 i) ≠ 0 := by
  simp only [seamOk,List.all_eq_true,List.mem_finRange,true_implies,Q.nz_iff,
    detect_eq,a.panel,Rat.cast_one,sidePlane]
  constructor
  · intro h i e
    obtain ⟨k,rfl⟩ := (Chart.seams i).mp e
    exact h k
  · exact fun h k => h _ ((Chart.seams _).mpr ⟨k,rfl⟩)

structure Border (w : I → V3 → Prop) (z : Frame) : Prop where
  planar : ∀ i, Separation.FlatFace {x | w i x}
  meet : ∀ i j, i ≠ j → ∃! f, w f (z.rim i) ∧ w f (z.rim j)

theorem Matches.side (a : z.Matches c) (bound : Border w z) (r : Covers rows w)
    (i : Index) (e : changing i) :
    ∃! f, w f (c.foot i) ∧ w f (c.foot (next i)) ∧
      (∀ x, w f x → (z.sidePlane rows i).atPt x = 0) ∧
      ∃ p, (z.sidePlane rows i).atPt p ≠ 0 := by
  have g : ∃! f, w f (c.foot i) ∧ w f (c.foot (next i)) := by
    rw [c.foot_eq,c.foot_eq,a.exact]
    exact bound.meet _ _ (z.order.injective.ne e)
  obtain ⟨f,⟨x,y⟩,only⟩ := g
  refine ⟨f,⟨x,y,?_⟩,fun j h => only j ⟨h.1,h.2.1⟩⟩
  have rep : presents (z.sideRows rows i) (w f) := by
    apply r.picked <;> simp only [embed_out,a.origin]
    · exact x
    · exact y
    · exact only
  apply supporting_ok _ _ _ (bound.planar _) rep
  · rw [a.origin,a.origin]
    exact c.feet_change i e
  · rw [a.origin]; exact x
  · rw [a.origin]; exact y

theorem Matches.placed (a : z.Matches c) (bound : Border w z) (r : Covers rows w)
    (mid : |c.drift| ≤ 1/2) :
    Placed z.m z.q w z.rim z.rank z.order (c.vary (c.trial z.q (z.seam rows))) := by
  have zero (i) (e : changing i) : (z.sidePlane rows i).atPt (c.foot i) = 0 ∧
      (z.sidePlane rows i).atPt (c.foot (next i)) = 0 ∧ ∃ x, (z.sidePlane rows i).atPt x ≠ 0 := by
    obtain ⟨_,⟨x,y,f,t⟩,_⟩ := a.side bound r i e
    exact ⟨f _ x,f _ y,t⟩
  have check (j : Fin 4) : z.seamOk rows j = true ↔ ∀ i, changing i →
      c.normal (z.sidePlane rows i) i (c.trial z.q j) ≠ 0 := by
    rw [a.seam_iff]
    refine forall_congr' fun i => forall_congr' fun e => ?_
    rw [c.normal_eval,(zero i e).1,zero_add,one_mul]
  obtain ⟨k,safe⟩ := c.trial_good (show 0 < (z.q:ℝ) by linarith only [a.valid.many])
    (z.sidePlane rows) (fun i e => (zero i e).1) (fun i e => (zero i e).2.1)
    (fun i e => (zero i e).2.2)
  have yes := (check (z.seam rows)).mp (hit _ ⟨k,(check k).mpr safe⟩)
  have good := a.valid.trial mid (z.seam rows)
  refine ⟨a.exact,a.scale,good.1,?_,?_⟩
  · rw [show DiskArms.center z.q z.rank = c.drift from a.drift.symm]
    exact good.2
  · intro f i e x y t tp W
    obtain ⟨b,⟨l,m,plane,_⟩,_⟩ := a.side bound r i e
    have g : ∃! f, w f (c.foot i) ∧ w f (c.foot (next i)) := by
      rw [c.foot_eq,c.foot_eq,a.exact]
      exact bound.meet _ _ (z.order.injective.ne e)
    have eq := g.unique (y₁ := f) (y₂ := b) ⟨x,y⟩ ⟨l,m⟩
    subst f
    refine ⟨z.sidePlane rows i,plane,(c.vary (c.trial z.q (z.seam rows))).point t i,
      .inr (.inr (.inl rfl)),?_⟩
    rw [c.normal_eval,(zero i e).1,zero_add]
    exact mul_ne_zero tp.ne' (yes _ e)

end Frame
end VertexDecision.DiskSection.Alg

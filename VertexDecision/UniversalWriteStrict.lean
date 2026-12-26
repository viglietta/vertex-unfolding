import VertexDecision.UniversalWriteMove

noncomputable section
namespace VertexDecision.UniversalWrite
open Flare Branches Retreat Filter _root_.Topology StrictTree Variants ContactOptions

variable {F V : Type} {T : StrictTree.Tree F} {p : V → V3} {u : F → V → Prop}
    {z : F → V → V2} {v : F → V} {d : Frame F V} {s : F → Stage}

structure Ready (p : V → V3) (u : F → V → Prop) (d : Frame F V)
    (T : StrictTree.Tree F) (v : F → V) (s : F → Stage) (z : F → V → V2) : Prop where
  rigid : StrictTree.Metric p u z
  sign : Up d z
  extreme : Extreme u z
  pin : ∀ i, i ≠ T.root → Link u z i (T.parent i) (v i)
  stages : ∀ i, i ≠ T.root → Stage.Joint (s i) (s (T.parent i)) (z i (v i))
  hinged : ∀ i, i ≠ T.root → shape u z i ∩ shape u z (T.parent i) = {z i (v i)}
  clearance : ∀ i j, i ≠ j → ¬ T.adj i j →
    Disjoint (shape u z i) (shape u z j) ∨ RetreatPair u z s i j

theorem Ready.link (r : Ready p u d T v s z) {t : ℝ} {P : Turn → Prop}
    (h : ∀ i, Stage.Works t P (s i)) (i : F) (hi : i ≠ T.root) :
    Link u (adjust s z t) i (T.parent i) (v i) := by
  obtain ⟨l,b,e⟩ := r.pin i hi
  refine ⟨l,b,?_⟩
  unfold adjust
  rw [← e]
  exact (r.stages i hi).saved (h i) (h _)

theorem extreme_pose (old : Extreme u z) {t : ℝ} {P : Turn → Prop}
    (h : ∀ i, Stage.Works t P (s i)) : Extreme u (adjust s z t) := by
  intro i x hx
  obtain ⟨⟨y,hy⟩,e⟩ := old i x hx
  have eq : rest u (adjust s z t) i x = (s i).pose t '' rest u z i x := by
    rw [rest,rest,Set.image_image]
    rfl
  rw [eq,move_hull (h i).rigid]
  refine ⟨⟨_,Set.mem_image_of_mem _ hy⟩,?_⟩
  rintro ⟨w,m,g⟩
  exact e ((move_injective (h i).rigid g) ▸ m)

variable [Fintype V]

theorem stable_side {i j : F} {x : V} (s : F → Stage)
    (h : Disjoint (convexHull ℝ (rest u z i x)) (shape u z j)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Disjoint (convexHull ℝ (rest u (adjust s z t) i x))
      (shape u (adjust s z t) j) := by
  have start : Disjoint (convexHull ℝ (rest u (adjust s z 0) i x)) (shape u (adjust s z 0) j) :=
    by rw [adjust_zero]; exact h
  exact disjoint_motion (a:=fun k => u i k ∧ k ≠ x) (b:=u j)
    (g:=fun t => adjust s z t i) (h:=fun t => adjust s z t j)
    (adjust_cont s z i) (adjust_cont s z j) start

theorem side_pair {i j : F} {x : V} (e : Extreme u z) (l : Link u z i j x) :
    shape u z i ∩ shape u z j = {z i x} ↔
      Disjoint (convexHull ℝ (rest u z i x)) (shape u z j) ∧
      Disjoint (convexHull ℝ (rest u z j x)) (shape u z i) := by
  obtain ⟨a,b,r⟩ := l
  obtain ⟨m,n⟩ := e _ _ a
  obtain ⟨g,f⟩ := e _ _ b
  rw [shape,shape,split_corner u z a,split_corner u z b,← r]
  have li : (rest u z i x).Finite := (Set.toFinite _).image _
  have lj : (rest u z j x).Finite := (Set.toFinite _).image _
  rw [← pin_iff li lj m g n (r.symm ▸ f),PinTest,
    gap_iff li (lj.insert _),gap_iff lj (li.insert _)]

theorem Ready.nearby (r : Ready p u d T v s z) (i : F) (hi : i ≠ T.root) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Extreme u (adjust s z t) →
      Link u (adjust s z t) i (T.parent i) (v i) →
      shape u (adjust s z t) i ∩ shape u (adjust s z t) (T.parent i) =
        {adjust s z t i (v i)} := by
  obtain ⟨l,h⟩ := (side_pair r.extreme (r.pin i hi)).mp (r.hinged i hi)
  filter_upwards [stable_side s l,stable_side s h] with t a b
  exact fun e f => (side_pair e f).mpr ⟨a,b⟩

variable [Fintype F]

theorem Ready.gaps (r : Ready p u d T v s z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → ¬ T.adj i j →
      Disjoint (shape u (adjust s z t) i) (shape u (adjust s z t) j) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases a : i ≠ j ∧ ¬ T.adj i j
  · rcases r.clearance i j a.1 a.2 with h|h
    · have start : Disjoint (shape u (adjust s z 0) i) (shape u (adjust s z 0) j) :=
        by rw [adjust_zero]; exact h
      have q := disjoint_motion (a:=u i) (b:=u j)
        (g:=fun t => adjust s z t i) (h:=fun t => adjust s z t j)
        (adjust_cont s z i) (adjust_cont s z j) start
      exact q.mono fun _ w _ _ => w
    exact (eventually_mem_nhdsWithin).mono fun _ w _ _ => retreat_gap h w
  exact Eventually.of_forall fun _ e f => (a ⟨e,f⟩).elim

theorem Ready.strict (r : Ready p u d T v s z) (m : ℕ) {L ε : ℝ}
    (big : 40000 ≤ L) (pos : 0 < ε) :
    ∃ a : ℕ → Turn, (∀ i, Narrow.Small (a i) ∧ 0 < (a i).s ∧ (a i).s < ε) ∧
      Ten.StrictSeries a m (Ten.Connector.long L) ∧ Ten.StrictSeries a m (Ten.Connector.short L) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ i, Stage.Works t
        (fun k => near ε k ∧ Ten.acceptsTurn L (a (m+2)) k) (s i)) ∧
        Fit p u d true T v Finset.univ (adjust s z t) := by
  obtain ⟨a,b,g,k,w⟩ := all_work s m big pos
  refine ⟨a,b,g,k,?_⟩
  filter_upwards [w.filter_mono nhdsWithin_le_nhds,r.gaps,
    eventually_all.mpr (fun i : {i // i ≠ T.root} => r.nearby i.val i.property)] with t h gaps q
  have adj (i : F) (hi : i ≠ T.root) : shape u (adjust s z t) i ∩
      shape u (adjust s z t) (T.parent i) = {adjust s z t i (v i)} :=
    q ⟨i,hi⟩ (extreme_pose r.extreme h) (r.link h i hi)
  refine ⟨h,?_,?_,?_,gaps,r.link h,fun i _ hi => adj i hi⟩
  · intro i x y l e
    exact ((h i).rigid _ _).trans (r.rigid i x y l e)
  · intro _ i
    exact lt_of_lt_of_eq (r.sign i) ((h i).det (z i (d.triple i).1)
      (z i (d.triple i).2.1) (z i (d.triple i).2.2)).symm
  intro i j ne
  by_cases pair : T.adj i j
  · rcases pair with ⟨hi,rfl⟩|⟨hj,rfl⟩
    · exact single_interior (adj _ hi)
    exact (single_interior (adj _ hj)).symm
  exact (gaps i j ne pair).mono interior_subset interior_subset

end VertexDecision.UniversalWrite

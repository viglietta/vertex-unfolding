import VertexDecision.UniversalOpenRoof

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn} {f : ℝ → ℕ → Turn}

def stripe (m : ℕ) (L : ℝ) (j : Bool) (z : V2) :=
  -(3*m+11:ℝ) < signX j z.1 + reach L j ∧ signX j z.1 + reach L j < 3 ∧
  -6 < z.2 ∧ z.2 < 3

theorem depth (big : 40000 ≤ L) (j : Bool) :
    1 < reach L j * World.key L j ∧ reach L j * World.key L j < 2 := by
  have h := (design big).1
  cases j
  · exact ⟨lt_trans (by norm_num) h.lo,h.hi⟩
  exact ⟨lt_trans (by norm_num) h.lo',h.hi'⟩

theorem stripe_of (big : 40000 ≤ L) (j : Bool) {z : V2}
    (lo : -(3*m+11:ℝ) < z.1) (hi : z.1 < 3) (low : -3 < z.2) (high : z.2 < 3) :
    stripe m L j (place L j z) := by
  have e : signX j (place L j z).1 + reach L j = z.1 := by
    cases j <;> simp [place,World.chart,World.mirror,signX]
  obtain ⟨b,c⟩ := depth big j
  rw [stripe,e]
  refine ⟨lo,hi,?_⟩
  change -6 < -(reach L j)*World.key L j+z.2 ∧ -(reach L j)*World.key L j+z.2 < 3
  constructor <;> linarith only [low,high,b,c]

theorem SmallPath.stripe_all (p : SmallPath f) (big : 40000 ≤ L) (j : Bool) (hi : i ≤ m+2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ points m L j (f t) i, stripe m L j z := by
  obtain ⟨v,b⟩ := key_bounds big j
  have s : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ row (World.key L j) m i,
      stripe m L j (move m L j (f t) i x) := by
    refine (row_finite _ _ _).eventually_all.mpr fun x hx => ?_
    obtain ⟨lo,up⟩ := x_span v b hi hx
    obtain ⟨l,u,_⟩ := band v b hi hx
    have h := p.limit (World.key L j) m i (m+3-i) x
    filter_upwards [h.fst_nhds.eventually (lt_mem_nhds lo),h.fst_nhds.eventually (gt_mem_nhds up),
      h.snd_nhds.eventually (lt_mem_nhds (lt_of_lt_of_le (by norm_num : (-3:ℝ) < -(5/2)) l)),
      h.snd_nhds.eventually (gt_mem_nhds (lt_of_le_of_lt u (by norm_num : (12/5:ℝ) < 3)))]
      with t d e g k
    exact stripe_of big j d e g k
  filter_upwards [s] with t q
  rw [points,live hi]
  rintro _ ⟨x,hx,rfl⟩
  exact q _ hx

structure Decorated (m : ℕ) (L : ℝ) (a : ℕ → Turn) : Prop where
  big : 40000 ≤ L
  rows : ∀ j, Clear m L j a
  span : ∀ j i, i ≤ m+2 → ∀ z ∈ points m L j a i, stripe m L j z
  low : ∀ j i, i ≤ m+2 → ∀ z ∈ points m L j a i, dot2 (normal L j) z < base j

theorem decorate (m : ℕ) (big : 40000 ≤ L) {ε : ℝ} (e : 0 < ε) :
    ∃ a, Ready m L ε a ∧ Decorated m L a := by
  obtain ⟨f,p,h⟩ := ready_path m big
  have g : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, Clear m L j (f t) :=
    eventually_all.mpr fun j => p.clear big _ (h.mono fun _ q => q.series j)
  have w : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, ∀ i : Fin (m+3),
      (∀ z ∈ points m L j (f t) i, stripe m L j z) ∧
      (∀ z ∈ points m L j (f t) i, dot2 (normal L j) z < base j) :=
    eventually_all.mpr fun j => eventually_all.mpr fun i =>
      (p.stripe_all big j (i:=i.val) (by omega)).and (p.ceiling big j (i:=i.val) (by omega) h)
  obtain ⟨t,r,d,u,k⟩ := (h.and (g.and (w.and
    ((gt_mem_nhds e).filter_mono nhdsWithin_le_nhds)))).exists
  exact ⟨f t,⟨fun i => ⟨(r.small i).1,(r.small i).2.1,lt_trans (r.small i).2.2 k⟩,
    r.series,r.turns⟩,big,d,fun j i hi => (u j ⟨i,by omega⟩).1,fun j i hi => (u j ⟨i,by omega⟩).2⟩

def center (L : ℝ) := Set.range (plate L (long L) (short L))

theorem center_eq (m : ℕ) (L : ℝ) (j : Bool) (a : ℕ → Turn) :
    points m L j a (m+3) = center L := by
  have h (x : Fin 10) : move m L j a (m+3) (localize L (long L) (short L) j x) =
      plate L (long L) (short L) x := by
    cases j <;> ext <;> simp [move,draw,push,place,World.chart,World.mirror,signX,World.key,
      reach,localize]
  rw [points,raw,ite_eq_left rfl]
  exact Set.Subset.antisymm (by rintro _ ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨x,(h x).symm⟩)
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,Set.mem_range_self x,h x⟩)

theorem middle_pin (h : i ≤ m+2) :
    move m L j a i (anchor (World.key L j) m i) = move m L j a (i+1) 0 := by
  simp only [move,Function.comp_apply,draw_pin h]

theorem points_eq (m : ℕ) (L : ℝ) (j : Bool) (a : ℕ → Turn) (i : ℕ) :
    convexHull ℝ (points m L j a i) = place L j '' flat m L j a i := by
  rw [points,move,Function.comp_def,← Set.image_image (place L j) (draw m L j a i),
    StrictTree.move_hull (place_rigid L j)]
  rfl

theorem Decorated.hinge (h : Decorated m L a) (j : Bool) (e : i ≤ m+2) :
    convexHull ℝ (points m L j a i) ∩ convexHull ℝ (points m L j a (i+1)) =
      {move m L j a (i+1) 0} := by
  rw [points_eq,points_eq,← Set.image_inter (StrictTree.move_injective (place_rigid L j)),
    (h.rows j).hinge i e,Set.image_singleton]
  rfl

theorem Decorated.apart (h : Decorated m L a) (j : Bool) (b : i+2 ≤ k) (e : k ≤ m+3) :
    Disjoint (convexHull ℝ (points m L j a i)) (convexHull ℝ (points m L j a k)) := by
  rw [points_eq,points_eq]
  exact Set.disjoint_image_of_injective (StrictTree.move_injective (place_rigid L j))
    ((h.rows j).apart i k b e)

end VertexDecision.Ten.Opening

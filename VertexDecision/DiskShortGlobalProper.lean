import VertexDecision.DiskShortGlobal

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Global
open Flare Flare.Sections Separation DiskArms

variable {F D : Type} {M q : ℝ} {walls : F → V3 → Prop} {rim : D → Fin 3 → V3}
    {rank : D → ℝ} {b : Batch D} {g : D → Fin 3} {W : D → V3}

variable (h : Global M q walls rim rank b g W)
include h

theorem candidate (d : D) : Candidate (b.chart d) q (W d) := by
  have mp : 0 < M := by linarith only [h.valid.space.big]
  exact ⟨1000*M*b.t d,mul_pos (by positivity) (h.valid.positive d),h.tip d⟩

theorem proper_core (d : D) (f : F) (p : Panel) (x : V3) :
    Hull (walls f) x ∧ Hull (faces b g W walls (.inr (d,p))) x ↔
      Hull (fun y => walls f y ∧ faces b g W walls (.inr (d,p)) y) x :=
  (h.valid.screen d f).proper (by linarith only [(b.chart d).big])
    ((h.candidate d).bounded (h.valid.positive d) (h.valid.ready d).valid
      ((profile b g d).subset _ _ p)) x

theorem ordered (d e : D) (le : rank d + 1 ≤ rank e) (x : V3)
    (a : Hull (· ∈ (b.chart d).points (b.t d) (W d)) x)
    (u : Hull (· ∈ (b.chart e).points (b.t e) (W e)) x) : False := by
  have s := h.valid.space
  have bound := barrier_bounds s.many le (h.valid.ready d).close (h.valid.ready e).close
  obtain ⟨k,m,sep⟩ := s.separate d e le
  let L := divider k (barrier q (rank d))
  apply lt_irrefl (L.atPt x)
  apply compare_hulls L _ a u
  intro v hv w hw
  obtain ⟨i,l⟩ := (h.candidate d).upper_bound (h.valid.positive d) (h.valid.ready d).valid
    (k := k) (by rwa [(h.valid.ready d).scale]) bound.1 v hv
  obtain ⟨j,r⟩ := (h.candidate e).lower_bound (h.valid.positive e) (h.valid.ready e).valid
    (k := k) (by rwa [(h.valid.ready e).scale]) bound.2 w hw
  rw [(h.valid.ready d).exact] at l
  rw [(h.valid.ready e).exact] at r
  exact l.trans_lt ((sep _ _).trans_le r)

theorem disjoint {d e : D} (ne : d ≠ e) (x : V3)
    (a : Hull (· ∈ (b.chart d).points (b.t d) (W d)) x)
    (u : Hull (· ∈ (b.chart e).points (b.t e) (W e)) x) : False := by
  rcases h.valid.space.order d e ne with le|le
  · exact h.ordered d e le x a u
  · exact h.ordered e d le x u a

theorem cross_disjoint {d e : D} (ne : d ≠ e) (p r : Panel) (x : V3)
    (a : Hull (faces b g W walls (.inr (d,p))) x)
    (u : Hull (faces b g W walls (.inr (e,r))) x) : False :=
  h.disjoint ne x (Hull.mono (fun _ z => (profile b g d).subset _ _ p z) a)
    (Hull.mono (fun _ z => (profile b g e).subset _ _ r z) u)

theorem proper (core : ∀ f j x, Hull (walls f) x → Hull (walls j) x →
      Hull (fun y => walls f y ∧ walls j y) x)
    (f j : F ⊕ D × Panel) (x : V3) :
    Hull (faces b g W walls f) x ∧ Hull (faces b g W walls j) x ↔
      Hull (fun y => faces b g W walls f y ∧ faces b g W walls j y) x := by
  refine ⟨?_,fun z => ⟨Hull.mono (fun _ p => p.1) z,Hull.mono (fun _ p => p.2) z⟩⟩
  rintro ⟨a,u⟩
  rcases f with f|⟨d,p⟩ <;> rcases j with j|⟨e,k⟩
  · exact core f j x a u
  · exact (h.proper_core e f k x).mp ⟨a,u⟩
  · exact Hull.mono (fun _ v => And.symm v) ((h.proper_core d j p x).mp ⟨u,a⟩)
  by_cases eq : d = e
  · subst e
    exact ((h.works d).proper p.1 k.1 p.2 k.2 x).mp ⟨a,u⟩
  exact (h.cross_disjoint eq p k x a u).elim

theorem core_only (f : F) (d : D) (i : DiskMap.Pt)
    (inWall : walls f ((b.chart d).pos (b.t d) (W d) i)) :
    ∃ k, i = DiskMap.base k := by
  let p := (b.chart d).pos (b.t d) (W d) i
  have hp : p ∈ (b.chart d).points (b.t d) (W d) := ⟨i,rfl⟩
  rcases (h.candidate d).rays (h.valid.positive d) (h.valid.ready d).valid p hp with
    ⟨k,e⟩|⟨r,v,t,a,e,tp,sp,_⟩
  · exact ⟨k,(b.chart d).position_injective (h.valid.positive d) (h.works d).high e.symm⟩
  have mp : 0 < (b.chart d).M := by linarith only [(b.chart d).big]
  have vel := sp.lift (b.chart d).big
  obtain ⟨l,sh,low,high⟩ := h.valid.screen d f
  have z := (high r a).1.trans_lt (shallow_increases sh mp r v tp vel.1 vel.2)
  exact False.elim (z.not_ge (e ▸ low p inWall))

theorem shared (f : F) (d : D) (p : Panel) {x : V3} (fx : walls f x)
    (px : faces b g W walls (.inr (d,p)) x) :
    p.1 = false ∧ (x = (profile b g d).foot p.2 ∨ x = (profile b g d).foot (next p.2)) := by
  have high (j : Index) (e : x = (profile b g d).point (b.t d) j) : False := by
    subst x
    obtain ⟨_,bad⟩ := h.core_only f d (DiskMap.band (keep (g d) j)) fx
    cases bad
  rcases p with ⟨_|_,i⟩
  · rcases px with p|p|p|p
    · exact ⟨rfl,.inl p⟩
    · exact ⟨rfl,.inr p⟩
    · exact (high _ p).elim
    exact (high _ p).elim
  rcases px with p|p|p
  · exact (high _ p).elim
  · exact (high _ p).elim
  subst x
  obtain ⟨_,bad⟩ := h.core_only f d DiskMap.tip fx
  cases bad

theorem cross_panel (f : F) (d : D) (p : Panel) {x y : V3} (ne : x ≠ y)
    (fx : walls f x) (fy : walls f y)
    (px : faces b g W walls (.inr (d,p)) x)
    (py : faces b g W walls (.inr (d,p)) y) :
    Across (walls f) (faces b g W walls (.inr (d,p))) := by
  rcases p with ⟨a,i⟩
  obtain ⟨rfl,hx⟩ := h.shared f d (a,i) fx px
  have hy := (h.shared f d (false,i) fy py).2
  let c := profile b g d
  have data : c.foot i ≠ c.foot (next i) ∧ walls f (c.foot i) ∧ walls f (c.foot (next i)) := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (ne rfl).elim
    · exact ⟨ne,fx,fy⟩
    · exact ⟨ne.symm,fy,fx⟩
    exact (ne rfl).elim
  have diff : orig c.g i ≠ orig c.g (next i) := by
    intro e
    exact data.1 (by rw [c.foot_eq,c.foot_eq,e])
  have keepNext : keep c.g (next i) = DiskSection.next (keep c.g i) :=
    (Profile.preserved c.g i).2.resolve_right (fun h => diff h.1.symm)
  have change : DiskMap.changing (keep c.g i) := by
    unfold DiskMap.changing DiskMap.orig
    rw [← keepNext]
    exact diff
  have far : walls f ((b.chart d).foot (DiskSection.next (keep c.g i))) := by
    rw [← keepNext]
    exact data.2.2
  have hit := (h.valid.ready d).across f _ change data.2.1 far _ (h.valid.positive d) (W d)
  change Across (walls f) ((b.chart d).lateral (b.t d) (keep c.g i)) at hit
  unfold Chart.lateral at hit
  rw [← keepNext] at hit
  exact hit

end VertexDecision.DiskSection.ShortBand.Global

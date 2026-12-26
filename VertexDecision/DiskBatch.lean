import VertexDecision.DiskMount

noncomputable section
namespace VertexDecision.DiskSection
open Flare DiskMap DiskArms Separation

variable {F D : Type} {M q : ℝ} {walls : F → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ}

structure Batch (D : Type) where
  sort : D → Order
  chart : D → Chart
  t : D → ℝ
  W : D → V3

namespace Batch

variable {b : Batch D}
def pos (b : Batch D) (d : D) := (b.chart d).pos (b.t d) (b.W d)
def panel (b : Batch D) (d : D) := (b.chart d).panel (b.t d) (b.W d)

def faces (b : Batch D) (walls : F → V3 → Prop) : F ⊕ D × Panel → V3 → Prop
  | .inl f => walls f
  | .inr (d,p) => b.panel d p

structure Valid (M q : ℝ) (walls : F → V3 → Prop) (rim : D → Fin 3 → V3)
    (rank : D → ℝ) (b : Batch D) : Prop where
  space : Spacing M q walls rim rank
  ready : ∀ d, Placed M q walls (rim d) (rank d) (b.sort d) (b.chart d)
  positive : ∀ d, 0 < b.t d
  allowed : ∀ d, (b.chart d).Allowed q (b.t d) (b.W d)

namespace Valid

variable (h : Valid M q walls rim rank b)

include h

theorem geometry (d : D) : (b.chart d).Geometry (b.t d) (b.W d) :=
  (h.allowed d).geometry (h.positive d)

theorem at_base (d : D) (k : Fin 3) : b.pos d (base k) = rim d (b.sort d k) :=
  congrFun (h.ready d).exact k

theorem screen (d : D) (f : F) :
    Screen (b.chart d).M {p | walls f p} (b.chart d).rim := by
  rw [(h.ready d).scale,Chart.rim,(h.ready d).exact,
    Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
  exact h.space.screens f d

theorem core_only (f : F) (d : D) (i : Pt) (inWall : walls f (b.pos d i)) :
    ∃ k, i = base k := by
  let p := b.pos d i
  have hp : p ∈ (b.chart d).points (b.t d) (b.W d) := ⟨i,rfl⟩
  rcases (h.allowed d).rays (h.positive d) (h.ready d).valid p hp with
    ⟨k,e⟩|⟨r,v,t,a,e,tp,sp,_⟩
  · exact ⟨k,(h.geometry d).distinct e.symm⟩
  · have mp : 0 < (b.chart d).M := by linarith only [(b.chart d).big]
    have vel := sp.lift (b.chart d).big
    obtain ⟨l,sh,low,high⟩ := h.screen d f
    have z := (high r a).1.trans_lt (shallow_increases sh mp r v tp vel.1 vel.2)
    exact False.elim (z.not_ge (e ▸ low p inWall))

theorem ordered (d e : D) (le : rank d + 1 ≤ rank e) (x : V3)
    (a : Hull (· ∈ (b.chart d).points (b.t d) (b.W d)) x)
    (u : Hull (· ∈ (b.chart e).points (b.t e) (b.W e)) x) : False := by
  have s := h.space
  have bound := barrier_bounds s.many le (h.ready d).close (h.ready e).close
  obtain ⟨k,m,sep⟩ := s.separate d e le
  let L := divider k (barrier q (rank d))
  apply lt_irrefl (L.atPt x)
  apply compare_hulls L _ a u
  intro v hv w hw
  obtain ⟨i,l⟩ := (h.allowed d).upper_bound (h.positive d) (h.ready d).valid
    (k := k) (by rwa [(h.ready d).scale]) bound.1 v hv
  obtain ⟨j,r⟩ := (h.allowed e).lower_bound (h.positive e) (h.ready e).valid
    (k := k) (by rwa [(h.ready e).scale]) bound.2 w hw
  rw [(h.ready d).exact] at l
  rw [(h.ready e).exact] at r
  exact l.trans_lt ((sep _ _).trans_le r)

theorem disjoint {d e : D} (ne : d ≠ e) (x : V3)
    (a : Hull (· ∈ (b.chart d).points (b.t d) (b.W d)) x)
    (u : Hull (· ∈ (b.chart e).points (b.t e) (b.W e)) x) : False := by
  rcases h.space.order d e ne with le|le
  · exact h.ordered d e le x a u
  · exact h.ordered e d le x u a

theorem equal_disk {d e : D} {i j : Pt} (eq : b.pos d i = b.pos e j) :
    d = e := by
  by_contra ne
  exact h.disjoint ne _ (.vertex ⟨i,rfl⟩) (.vertex ⟨j,eq.symm⟩)

theorem at_panel (d : D) (g : Panel) (x : V3) :
    b.panel d g x ↔ ∃ i, has g i ∧ b.pos d i = x := by
  unfold panel
  rw [(h.geometry d).indexed]
  rfl

theorem proper (core : ∀ f g x, Hull (walls f) x → Hull (walls g) x →
      Hull (fun y => walls f y ∧ walls g y) x)
    (f g : F ⊕ D × Panel) (x : V3) :
    Hull (b.faces walls f) x ∧ Hull (b.faces walls g) x ↔
      Hull (fun y => b.faces walls f y ∧ b.faces walls g y) x := by
  refine ⟨?_,fun z => ⟨Hull.mono (fun _ p => p.1) z,Hull.mono (fun _ p => p.2) z⟩⟩
  rintro ⟨a,u⟩
  rcases f with f|⟨d,p⟩ <;> rcases g with g|⟨e,k⟩
  · exact core f g x a u
  · exact ((h.allowed e).proper_core (h.positive e) (h.ready e).valid (h.screen e f) k x).mp ⟨a,u⟩
  · have z := ((h.allowed d).proper_core (h.positive d) (h.ready d).valid (h.screen d g) p x).mp ⟨u,a⟩
    exact Hull.mono (fun _ v => And.symm v) z
  · by_cases eq : d = e
    · subst e
      exact ((h.geometry d).proper p k x).mp ⟨a,u⟩
    · exact False.elim (h.disjoint eq x (Hull.mono (fun _ z => (b.chart d).panel_subset _ _ p z) a)
        (Hull.mono (fun _ z => (b.chart e).panel_subset _ _ k z) u))

theorem cross_panel (f : F) (d : D) (g : Panel) {x y : V3} (ne : x ≠ y)
    (fx : walls f x) (fy : walls f y) (gx : b.panel d g x) (gy : b.panel d g y) :
    Across (walls f) (b.panel d g) := by
  obtain ⟨i,hi,rfl⟩ := (h.at_panel d g x).mp gx
  obtain ⟨j,hj,rfl⟩ := (h.at_panel d g y).mp gy
  obtain ⟨u,rfl⟩ := h.core_only f d i fx
  obtain ⟨v,rfl⟩ := h.core_only f d j fy
  have uv : u ≠ v := fun e => ne (congrArg (fun k => b.pos d (base k)) e)
  rcases g with ⟨a,w⟩
  change a = false ∧ sees w u at hi
  change a = false ∧ sees w v at hj
  obtain ⟨rfl,hu⟩ := hi
  have left : orig w = u ∨ orig w = v := by
    rcases hu with h1|h1 <;> rcases hj.2 with h2|h2
    · exact .inl h1
    · exact .inl h1
    · exact .inr h2
    · exact (uv (h1.symm.trans h2)).elim
  have right : orig (next w) = u ∨ orig (next w) = v := by
    rcases hu with h1|h1 <;> rcases hj.2 with h2|h2
    · exact (uv (h1.symm.trans h2)).elim
    · exact .inr h2
    · exact .inl h1
    · exact .inl h1
  have e : changing w := by
    unfold changing
    unfold sees at hu
    have hv := hj.2
    unfold sees at hv
    grind
  have foot (k : Index) (a : orig k = u ∨ orig k = v) : walls f ((b.chart d).foot k) := by
    rw [Chart.foot_eq]
    change walls f (b.pos d (base (orig k)))
    rcases a with p|p
    · rwa [p]
    · rwa [p]
  exact (h.ready d).across f w e (foot w left) (foot _ right) _ (h.positive d) _

theorem nonflat (core : ∀ f g x y, f ≠ g → x ≠ y → walls f x → walls f y →
      walls g x → walls g y → Across (walls f) (walls g) ∨ Across (walls g) (walls f))
    (f g : F ⊕ D × Panel) (x y : V3) (fg : f ≠ g) (ne : x ≠ y)
    (fx : b.faces walls f x) (fy : b.faces walls f y)
    (gx : b.faces walls g x) (gy : b.faces walls g y) :
    Across (b.faces walls f) (b.faces walls g) ∨ Across (b.faces walls g) (b.faces walls f) := by
  rcases f with f|⟨d,p⟩ <;> rcases g with g|⟨e,k⟩
  · exact core f g x y (fun h => fg (congrArg Sum.inl h)) ne fx fy gx gy
  · exact .inl (h.cross_panel f e k ne fx fy gx gy)
  · exact .inr (h.cross_panel g d p ne gx gy fx fy)
  · obtain ⟨i,hi,rfl⟩ := (h.at_panel d p x).mp fx
    obtain ⟨j,hj,rfl⟩ := (h.at_panel d p y).mp fy
    obtain ⟨u,hu,eu⟩ := (h.at_panel e k _).mp gx
    obtain ⟨v,hv,ev⟩ := (h.at_panel e k _).mp gy
    have ed := h.equal_disk eu
    subst e
    have ui := (h.geometry d).distinct eu
    have vj := (h.geometry d).distinct ev
    subst u v
    exact (h.geometry d).nonflat p k i j (fun a => fg (by rw [a]))
      (fun a => ne (congrArg (b.pos d) a)) hi hj hu hv

end Valid
end Batch

theorem Spacing.build (s : Spacing M q walls rim rank) (f : Frames walls rim)
    (t : D → ℝ) (tp : ∀ d, 0 < t d) (height : D → ℝ) :
    ∃ b : Batch D, b.Valid M q walls rim rank ∧ b.t = t ∧
      ∀ d, ∃ T, height d ≤ T ∧ Branches.Tall (b.chart d).O (b.W d) T := by
  choose σ c hc using s.place f
  have choice (d : D) := ((c d).choices (hc d).valid (tp d)).high (height d)
  choose T tall w hw good using choice
  exact ⟨⟨σ,c,t,w⟩,⟨s,hc,tp,good⟩,rfl,fun d => ⟨T d,tall d,hw d⟩⟩

end VertexDecision.DiskSection

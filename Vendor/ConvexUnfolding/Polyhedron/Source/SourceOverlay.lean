module

public import ConvexUnfolding.Polyhedron.Source.SourceRows

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Actual dictionary overlays of the literal source rows, preserving every fixed
non-root face. The source fan is read with the exact macro corner ASTs. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.SourceOverlay
open ConvexUnfolding.SectionC
open ExprSafety LiteralStellarBirth HistoryPlan KeyedInterpreter DictionaryAlgebra
  SourcePlaneLiteral SourceFanGeometry SourceRootedFan SourceReferenceGradients
  SourceRows LookupAssociation FixedAssociation FixedSourceBoundary SourceRootAdapter
  CircuitProgram SourceConstructor SourceFinitePrecision SourcePlacement SourceHeightCompiler
open PairedHistory (Cell)

def overlay (state : State) (previous next : Nat) (g : Gradient) (gs : List Gradient) : State :=
  ⟨putPoints state.points (pointRows next g gs),
    putNormals (putNormal state.normals (0,1,2) none) (normalRows previous next g gs)⟩

def PointFrame (points : Nat → Option E3) (cs : List Cell) : Prop :=
  ∀c, c∈cs → points c.labels.1=some c.facet.p0 ∧
    points c.labels.2.1=some c.facet.p1 ∧ points c.labels.2.2=some c.facet.p2

theorem putSourcePoints_below (p : Nat → Option E3) (next : Nat) (g : Gradient)
    (gs : List Gradient) (v : Nat) (hv : v<next) :
    putPoints p (pointRows next g gs) v=p v := by
  apply putPoints_outside
  intro r hr
  have hb := pointRows_bounds next g gs r hr
  omega

theorem source_point_frame (points : Nat → Option E3) (r0 r1 p : E3)
    (previous next : Nat) (g : Gradient) (gs : List Gradient)
    (h0 : points 0=some r0) (h1 : points 1=some r1) (hp : points previous=some p)
    (hprev : 2≤previous) (hnext : previous<next) :
    PointFrame (putPoints points (pointRows next g gs)) (cells r0 r1 p previous next g gs) := by
  induction gs generalizing points p previous next g with
  | nil =>
    intro c hc
    have he := List.mem_singleton.mp hc
    subst c
    exact ⟨h0,h1,hp⟩
  | cons h hs ih =>
    let q := sourcePoint g.1 g.2 h.1 h.2
    let points' := putPoint points next q
    have h0' : points' 0=some r0 := by simp [points',putPoint,show 0≠next by omega,h0]
    have h1' : points' 1=some r1 := by simp [points',putPoint,show 1≠next by omega,h1]
    have hq' : points' next=some q := by simp [points',putPoint]
    have htail := ih points' q next (next+1) h h0' h1' hq' (by omega) (by omega)
    have k0 : putPoints points (pointRows next g (h::hs)) 0=some r0 := by
      rw [putSourcePoints_below _ _ _ _ _ (by omega),h0]
    have k1 : putPoints points (pointRows next g (h::hs)) 1=some r1 := by
      rw [putSourcePoints_below _ _ _ _ _ (by omega),h1]
    have kp : putPoints points (pointRows next g (h::hs)) previous=some p := by
      rw [putSourcePoints_below _ _ _ _ _ hnext,hp]
    have kq : putPoints points (pointRows next g (h::hs)) next=some q :=
      putPoints_member _ _ (pointRows_distinct next g (h::hs)) (next,q) (by simp [pointRows,q])
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ⟨kp,k0,kq⟩
    · rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨k1,kp,kq⟩
      · exact htail c hc

theorem source_reads (state : State) (r0 r1 p : E3)
    (previous next : Nat) (g : Gradient) (gs : List Gradient)
    (h0 : state.points 0=some r0) (h1 : state.points 1=some r1) (hp : state.points previous=some p)
    (hprev : 2≤previous) (hnext : previous<next) :
    ∀c, c∈cells r0 r1 p previous next g gs →
      readFacet (overlay state previous next g gs) c.labels=some c.facet := by
  have hpoints := source_point_frame state.points r0 r1 p previous next g gs h0 h1 hp hprev hnext
  intro c hc
  have hrow : (c.labels,c.facet.normal)∈normalRows previous next g gs := by
    rw [←cells_normals r0 r1 p previous next g gs]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  have hnormal := putNormals_member (putNormal state.normals (0,1,2) none)
    _ (normalRows_distinct previous next g gs hprev hnext) _ hrow
  obtain ⟨k0,k1,k2⟩ := hpoints c hc
  exact (readFacet_some _ _ _).mpr ⟨k0,k1,k2,hnormal⟩

theorem source_frame (state : State) (r0 r1 p : E3)
    (previous next : Nat) (g : Gradient) (gs : List Gradient)
    (hn : NormalExtensional state.normals)
    (h0 : state.points 0=some r0) (h1 : state.points 1=some r1) (hp : state.points previous=some p)
    (hprev : 2≤previous) (hnext : previous<next) :
    Frame (overlay state previous next g gs) (cells r0 r1 p previous next g gs) :=
  ⟨putNormals_extensional _ _ (putNormal_extensional _ _ _ hn),
    source_reads state r0 r1 p previous next g gs h0 h1 hp hprev hnext⟩

theorem read_source_faces (state : State) (r0 r1 p : E3)
    (previous next : Nat) (g : Gradient) (gs : List Gradient)
    (hn : NormalExtensional state.normals)
    (h0 : state.points 0=some r0) (h1 : state.points 1=some r1) (hp : state.points previous=some p)
    (hprev : 2≤previous) (hnext : previous<next) :
    readFaces (overlay state previous next g gs) (labels previous next gs.length)=
      some (rootedFan r0 r1 p g gs) := by
  have h := HistoryAssociation.readFaces_of_frame _ _
    (source_frame state r0 r1 p previous next g gs hn h0 h1 hp hprev hnext)
  simpa only [cells_labels,cells_facets] using h

/-- Every source normal row touches an allocated source vertex. This includes
the terminal base row, whose previous vertex is the last source vertex. -/
theorem normalRows_touches_interval (previous next : Nat) (g : Gradient) (gs : List Gradient)
    (hgs : 0<gs.length) (r : NormalRow) (hr : r∈normalRows previous next g gs) :
    ∃v, next≤v ∧ v<next+gs.length ∧ v∈corners r.1 := by
  induction gs generalizing previous next g with
  | nil => simp at hgs
  | cons h hs ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨next,by omega,by simp only [List.length_cons]; omega,by simp [corners]⟩
    · rcases List.mem_cons.mp hr with rfl|hr
      · exact ⟨next,by omega,by simp only [List.length_cons]; omega,by simp [corners]⟩
      · cases hs with
        | nil =>
          have he := List.mem_singleton.mp hr
          subst r
          exact ⟨next,by omega,by simp,by simp [corners]⟩
        | cons k ks =>
          obtain ⟨v,hv,hb,hm⟩ := ih next (next+1) h (by simp) hr
          exact ⟨v,by omega,by simp only [List.length_cons] at hb ⊢; omega,hm⟩

theorem overlay_keeps_fixed_face (state : State) (previous next : Nat) (g : Gradient)
    (gs : List Gradient) (hgs : 0<gs.length) (q : Labels) (f : EFacet)
    (hq : readFacet state q=some f) (hroot : ¬SameFace q (0,1,2))
    (hfresh : ∀v, next≤v → v<next+gs.length → state.points v=none) :
    readFacet (overlay state previous next g gs) q=some f := by
  obtain ⟨h0,h1,h2,hn⟩ := (readFacet_some state q f).mp hq
  have houtside : ∀v, v∈corners q → ¬(next≤v ∧ v<next+gs.length) := by
    intro v hv hinterval
    exact readFacet_fresh state q f v hq (hfresh v hinterval.1 hinterval.2) hv
  have hk (v : Nat) (hv : v∈corners q) :
      putPoints state.points (pointRows next g gs) v=state.points v := by
    apply putPoints_outside
    intro r hr he
    have hb := pointRows_bounds next g gs r hr
    exact houtside v hv (by simpa only [←he] using hb)
  have hnormal : putNormals (putNormal state.normals (0,1,2) none)
      (normalRows previous next g gs) q=state.normals q := by
    rw [putNormals_outside]
    · simp [putNormal,hroot]
    · intro r hr he
      obtain ⟨v,hv,hb,hm⟩ := normalRows_touches_interval previous next g gs hgs r hr
      exact houtside v ((same_mem he v).mpr hm) ⟨hv,hb⟩
  apply (readFacet_some _ _ _).mpr
  refine ⟨?_,?_,?_,hnormal.trans hn⟩
  · exact (hk q.1 (by simp [corners])).trans h0
  · exact (hk q.2.1 (by simp [corners])).trans h1
  · exact (hk q.2.2 (by simp [corners])).trans h2

theorem putPoints_none_iff (p : Nat → Option E3) (rs : List PointRow) (v : Nat) :
    putPoints p rs v=none ↔ p v=none ∧ ¬∃r, r∈rs ∧ r.1=v := by
  induction rs generalizing p with
  | nil => simp [putPoints]
  | cons r rs ih =>
    rw [putPoints,ih]
    by_cases he : v=r.1
    · simp [putPoint,he]
    · simp [putPoint,he,show r.1≠v from Ne.symm he]

def macroOverlay (state : State) (T L : Nat) (weights : List Nat) (bits : Nat) : State :=
  overlay state 2 285 (firstGradient (rootY,0) (sourceHeights T L weights bits))
    (tailGradients (rootY,0) (sourceHeights T L weights bits))

theorem actual_source_reads (env : List Node) (T L : Nat) (weights : List Nat) (bits : Nat)
    (relief : Nat → Rat) (last : State)
    (ho : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last) :
    readFaces (macroOverlay last T L weights bits) (labels 2 285 weights.length)=
      some (macroSourceFan env T L weights bits) := by
  obtain ⟨h0,h1,h2,_⟩ := fixed_source_lookups env weights.length relief last ho
  obtain ⟨_,computed,_,hkey,_,_,_,hframe,_,_,_⟩ := fixed_keyed_association env weights.length relief
  have he : computed=last := Option.some.inj (hkey.symm.trans ho)
  subst computed
  have h := read_source_faces last (macroRoot0 env) (macroRoot1 env) (macroRoot2 env)
    2 285 (firstGradient (rootY,0) (sourceHeights T L weights bits))
    (tailGradients (rootY,0) (sourceHeights T L weights bits)) hframe.1 h0 h1 h2 (by decide) (by decide)
  simpa only [tailGradients_length,sourceHeights_length,macroOverlay,macroSourceFan] using h

theorem actual_full_point_domain (env : List Node) (T L : Nat) (weights : List Nat) (bits : Nat)
    (relief : Nat → Rat) (last : State)
    (ho : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last) (v : Nat) :
    (macroOverlay last T L weights bits).points v=none ↔ ¬v<901+weights.length := by
  change putPoints _ _ v=none ↔ _
  rw [putPoints_none_iff,pointRows_coverage,tailGradients_length,sourceHeights_length,
    SourceLabelAllocation.fixed_points_none_iff env weights.length relief last ho v]
  omega

theorem actual_fixed_face_preserved (env : List Node) (T L : Nat) (weights : List Nat) (bits : Nat)
    (relief : Nat → Rat) (last : State)
    (ho : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hN : 0<weights.length) (q : Labels) (f : EFacet)
    (hq : readFacet last q=some f) (hroot : ¬SameFace q (0,1,2)) :
    readFacet (macroOverlay last T L weights bits) q=some f := by
  apply overlay_keeps_fixed_face last 2 285 _ _
    (by simpa only [tailGradients_length,sourceHeights_length] using hN) q f hq hroot
  intro v hlo hhi
  have hhi' : v<285+weights.length := by
    simpa only [tailGradients_length,sourceHeights_length] using hhi
  have hv : v=285+(v-285) := by omega
  rw [hv]
  exact SourceLabelAllocation.fixed_source_interval_empty env weights.length relief last ho
    (v-285) (by omega)

theorem actual_root_normal_removed (state : State) (T L : Nat) (weights : List Nat) (bits : Nat)
    (hN : 0<weights.length) :
    (macroOverlay state T L weights bits).normals (0,1,2)=none := by
  change putNormals _ _ (0,1,2)=none
  rw [putNormals_outside]
  · simp [putNormal,same_refl]
  · intro r hr he
    obtain ⟨v,hlo,hhi,hm⟩ := normalRows_touches_interval 2 285 _ _
      (by simpa only [tailGradients_length,sourceHeights_length] using hN) r hr
    have hroot := (same_mem he v).mpr hm
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hroot
    omega

end ConvexUnfolding.SectionD.SourceOverlay

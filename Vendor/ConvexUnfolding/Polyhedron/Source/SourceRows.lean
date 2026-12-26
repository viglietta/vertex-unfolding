module

public import ConvexUnfolding.Polyhedron.Source.SourceLabelAllocation
public import ConvexUnfolding.Polyhedron.Source.SourceRootedFan

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Literal independent source point rows, unordered normal rows, and labelled
cells. Every new point is the two-plane expression of source_family; no old
point AST is substituted into its formula. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.SourceRows
open ConvexUnfolding.SectionC
open ExprSafety LiteralStellarBirth HistoryPlan KeyedInterpreter DictionaryAlgebra
  SourcePlaneLiteral SourceFanGeometry SourceRootedFan SourceReferenceGradients
open PairedHistory (Cell)

abbrev PointRow := Nat × E3
abbrev NormalRow := Labels × E3

def pointRows (next : Nat) (g : Gradient) : List Gradient → List PointRow
  | [] => []
  | h::hs => (next,sourcePoint g.1 g.2 h.1 h.2)::pointRows (next+1) h hs

def normalRows (previous next : Nat) (g : Gradient) : List Gradient → List NormalRow
  | [] => [((0,1,previous),normal g.1 g.2)]
  | h::hs =>
      ((previous,0,next),normal g.1 g.2)::
      ((1,previous,next),reflectX (normal g.1 g.2))::normalRows next (next+1) h hs

def cells (r0 r1 p : E3) (previous next : Nat) (g : Gradient) : List Gradient → List Cell
  | [] => [⟨(0,1,previous),rootedBase r0 r1 p (normal g.1 g.2)⟩]
  | h::hs =>
      let q := sourcePoint g.1 g.2 h.1 h.2
      ⟨(previous,0,next),rootedLeft r0 p q (normal g.1 g.2)⟩::
      ⟨(1,previous,next),rootedRight r1 p q (normal g.1 g.2)⟩::
      cells r0 r1 q next (next+1) h hs

def labels (previous next : Nat) : Nat → List Labels
  | 0 => [(0,1,previous)]
  | n+1 => (previous,0,next)::(1,previous,next)::labels next (next+1) n

def putPoints : (Nat → Option E3) → List PointRow → Nat → Option E3
  | p,[] => p
  | p,(v,x)::rs => putPoints (putPoint p v x) rs

def putNormals : (Labels → Option E3) → List NormalRow → Labels → Option E3
  | p,[] => p
  | p,(v,x)::rs => putNormals (putNormal p v (some x)) rs

theorem cells_facets (r0 r1 p : E3) (previous next : Nat) (g : Gradient) (gs : List Gradient) :
    (cells r0 r1 p previous next g gs).map Cell.facet=rootedFan r0 r1 p g gs := by
  induction gs generalizing p previous next g with
  | nil => rfl
  | cons h hs ih => simp only [cells,rootedFan,List.map_cons,ih]

theorem cells_labels (r0 r1 p : E3) (previous next : Nat) (g : Gradient) (gs : List Gradient) :
    (cells r0 r1 p previous next g gs).map Cell.labels=labels previous next gs.length := by
  induction gs generalizing p previous next g with
  | nil => rfl
  | cons h hs ih => simp only [cells,labels,List.length_cons,List.map_cons,ih]

theorem cells_normals (r0 r1 p : E3) (previous next : Nat) (g : Gradient) (gs : List Gradient) :
    (cells r0 r1 p previous next g gs).map (fun c => (c.labels,c.facet.normal))=
      normalRows previous next g gs := by
  induction gs generalizing p previous next g with
  | nil => rfl
  | cons h hs ih => simp only [cells,normalRows,List.map_cons,ih]; rfl

theorem pointRows_length (next : Nat) (g : Gradient) (gs : List Gradient) :
    (pointRows next g gs).length=gs.length := by
  induction gs generalizing next g with
  | nil => rfl
  | cons h hs ih => simp only [pointRows,List.length_cons,ih]

theorem normalRows_length (previous next : Nat) (g : Gradient) (gs : List Gradient) :
    (normalRows previous next g gs).length=2*gs.length+1 := by
  induction gs generalizing previous next g with
  | nil => rfl
  | cons h hs ih => simp only [normalRows,List.length_cons,ih]; omega

theorem labels_length (previous next n : Nat) : (labels previous next n).length=2*n+1 := by
  induction n generalizing previous next with
  | zero => rfl
  | succ n ih => simp only [labels,List.length_cons,ih]; omega

theorem pointRows_bounds (next : Nat) (g : Gradient) (gs : List Gradient) (r : PointRow)
    (hr : r∈pointRows next g gs) : next≤r.1 ∧ r.1<next+gs.length := by
  induction gs generalizing next g with
  | nil => simp [pointRows] at hr
  | cons h hs ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · simp only [List.length_cons]; omega
    · have hh := ih (next+1) h hr
      simp only [List.length_cons]; omega

theorem pointRows_coverage (next : Nat) (g : Gradient) (gs : List Gradient) (v : Nat) :
    (∃r, r∈pointRows next g gs ∧ r.1=v) ↔ next≤v ∧ v<next+gs.length := by
  constructor
  · rintro ⟨r,hr,rfl⟩; exact pointRows_bounds next g gs r hr
  · intro hv
    induction gs generalizing next g with
    | nil => simp only [List.length_nil,Nat.add_zero] at hv; omega
    | cons h hs ih =>
      by_cases he : v=next
      · subst v
        exact ⟨(next,sourcePoint g.1 g.2 h.1 h.2),by simp [pointRows],rfl⟩
      · obtain ⟨r,hr,heq⟩ := ih (next+1) h (by simp only [List.length_cons] at hv; omega)
        exact ⟨r,List.mem_cons_of_mem _ hr,heq⟩

theorem pointRows_distinct (next : Nat) (g : Gradient) (gs : List Gradient) :
    (pointRows next g gs).Pairwise (fun a b => a.1≠b.1) := by
  induction gs generalizing next g with
  | nil => simp [pointRows]
  | cons h hs ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (next+1) h⟩
    intro r hr he
    have hb := pointRows_bounds (next+1) h hs r hr
    omega

theorem normalRows_shape (previous next : Nat) (g : Gradient) (gs : List Gradient)
    (r : NormalRow) (hr : r∈normalRows previous next g gs) :
    (0∈corners r.1 ∧ 1∈corners r.1) ∨ ∃v, next≤v ∧ v∈corners r.1 := by
  induction gs generalizing previous next g with
  | nil =>
    have he := List.mem_singleton.mp hr
    subst r
    exact Or.inl ⟨by simp [corners],by simp [corners]⟩
  | cons h hs ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact Or.inr ⟨next,Nat.le_refl _,by simp [corners]⟩
    · rcases List.mem_cons.mp hr with rfl|hr
      · exact Or.inr ⟨next,Nat.le_refl _,by simp [corners]⟩
      · rcases ih next (next+1) h hr with hb|⟨v,hv,hm⟩
        · exact Or.inl hb
        · exact Or.inr ⟨v,by omega,hm⟩

theorem normalRows_avoid (previous next : Nat) (g : Gradient) (gs : List Gradient)
    (q : Labels) (hq : ∀v, v∈corners q → v<next)
    (hp : 0∉corners q ∨ 1∉corners q) :
    ∀r, r∈normalRows previous next g gs → ¬SameFace q r.1 := by
  intro r hr he
  rcases normalRows_shape previous next g gs r hr with hb|⟨v,hv,hm⟩
  · rcases hp with h0|h1
    · exact h0 ((same_mem he 0).mpr hb.1)
    · exact h1 ((same_mem he 1).mpr hb.2)
  · have hlt := hq v ((same_mem he v).mpr hm)
    omega

theorem normalRows_distinct (previous next : Nat) (g : Gradient) (gs : List Gradient)
    (hp : 2≤previous) (hn : previous<next) :
    (normalRows previous next g gs).Pairwise (fun a b => ¬SameFace a.1 b.1) := by
  induction gs generalizing previous next g with
  | nil => simp [normalRows]
  | cons h hs ih =>
    have hleft : 1∉corners (previous,0,next) := by simp [corners]; omega
    have hright : 0∉corners (1,previous,next) := by simp [corners]; omega
    have hlbound : ∀v, v∈corners (previous,0,next) → v<next+1 := by
      intro v hv
      simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hv
      omega
    have hrbound : ∀v, v∈corners (1,previous,next) → v<next+1 := by
      intro v hv
      simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hv
      omega
    have hlavoid := normalRows_avoid next (next+1) h hs (previous,0,next) hlbound (Or.inr hleft)
    have hravoid := normalRows_avoid next (next+1) h hs (1,previous,next) hrbound (Or.inl hright)
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_cons.mpr ⟨hravoid,ih next (next+1) h (by omega) (by omega)⟩⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · intro he
      exact hleft ((same_mem he 1).mpr (by simp [corners]))
    · exact hlavoid r hr

theorem putPoints_outside (p : Nat → Option E3) (rs : List PointRow) (v : Nat)
    (hv : ∀r, r∈rs → v≠r.1) : putPoints p rs v=p v := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    rw [putPoints,ih _ (fun q hq => hv q (by simp [hq]))]
    simp only [putPoint,hv r (by simp),ite_false]

theorem putPoints_member (p : Nat → Option E3) (rs : List PointRow)
    (hd : rs.Pairwise (fun a b => a.1≠b.1)) (r : PointRow) (hr : r∈rs) :
    putPoints p rs r.1=some r.2 := by
  induction rs generalizing p with
  | nil => simp at hr
  | cons q rs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hr with rfl|hr
    · rw [putPoints,putPoints_outside _ _ r.1 hhead]
      simp [putPoint]
    · exact ih _ htail hr

theorem putNormals_outside (p : Labels → Option E3) (rs : List NormalRow) (q : Labels)
    (hq : ∀r, r∈rs → ¬SameFace q r.1) : putNormals p rs q=p q := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    rw [putNormals,ih _ (fun t ht => hq t (by simp [ht]))]
    simp only [putNormal,hq r (by simp),ite_false]

theorem putNormals_member (p : Labels → Option E3) (rs : List NormalRow)
    (hd : rs.Pairwise (fun a b => ¬SameFace a.1 b.1)) (r : NormalRow) (hr : r∈rs) :
    putNormals p rs r.1=some r.2 := by
  induction rs generalizing p with
  | nil => simp at hr
  | cons q rs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hr with rfl|hr
    · rw [putNormals,putNormals_outside _ _ r.1 hhead]
      simp [putNormal,same_refl]
    · exact ih _ htail hr

theorem putNormals_extensional (p : Labels → Option E3) (rs : List NormalRow)
    (hp : NormalExtensional p) : NormalExtensional (putNormals p rs) := by
  induction rs generalizing p with
  | nil => exact hp
  | cons r rs ih => exact ih _ (putNormal_extensional _ _ _ hp)

end ConvexUnfolding.SectionD.SourceRows

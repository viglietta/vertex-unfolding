import VertexDecision.StreetPlan

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Slice

variable {V T P : Type} (L : Outline V T P) (special : P)
variable {w : Option P} {b : Bool} {p : P}

def marks (t : Triangle V T P) : Set (Corner V T P) := {.inr t.a,.inr t.b,t.c}

def hole (V : Type) (d : Old T P) : Set (Corner V T P) :=
  {.inr (0,d),.inr (1,d),.inr (2,d)}

def carrier (S : Set (Corner V T P)) :=
  (∃ Q, L.oldCell Q ∧ (∀ w, L.replaced w ≠ Q) ∧ S = embedAtom '' Q) ∨
    ∃ w, L.onStreet special w S

theorem exit_street (w : Option P) :
    L.onStreet special w (marks (L.exitFan special w)) := by
  refine ⟨_,_,Road.exit special w,?_⟩
  have g : w.getD special = (last special w).2 := by cases w <;> rfl
  change marks _ = L.parent _ _ _ _
  ext k
  simp only [marks,exitFan,parent,stop,wallPeak,endAt,g,ite_true,
    Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem entry_street (b : Bool) (p : P) :
    L.onStreet special (host special b p) (marks (L.entryFan special b p)) := by
  unfold entryFan
  dsimp only
  split
  · next q =>
    rcases q with ⟨rfl,e⟩
    rw [show host special true p = some p by simp [host,e]]
    exact ⟨_,_,Road.middle special p e,rfl⟩
  · next q =>
    refine ⟨_,_,Road.entry special b p q,?_⟩
    change marks _ = L.parent _ _ _ _
    ext k
    simp only [marks,parent,stop,wallPeak,startAt,host_val,Bool.false_eq_true,ite_false,
      Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto

theorem cut_street (b : Bool) (p : P) (S : Set (Corner V T P))
    (e : Slice.Star (.inr (slot b p 0)) (.inr (slot b p 2))
      (L.wallPeak (host special b p)) (.inr (slot b p 1)) S) :
    L.onStreet special (host special b p) S := by
  refine ⟨_,_,Road.slot special b p,?_⟩
  simp only [localCell,stop,host_val,Bool.false_eq_true,ite_false,ite_true]
  exact e

theorem notch_street (i : Fin 3) (b : Bool) (p : P) :
    L.onStreet special (host special b p) (marks (L.notch special i b p)) := by
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
  · exact L.entry_street special b p
  · apply L.cut_street
    right;right
    ext k
    simp only [marks,notch,wallPeak,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · apply L.cut_street
    right;left
    ext k
    simp only [marks,notch,wallPeak,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto

theorem hole_street (b : Bool) (p : P) :
    L.onStreet special (host special b p) (hole V (if b then second p else first p)) := by
  apply L.cut_street
  left
  ext k
  simp only [slot,hole,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem marks_order (t : Triangle V T P) (b : Bool) : marks (t.order b) = marks t := by
  cases b
  · rfl
  ext
  simp only [marks,Triangle.order,ite_true,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem roof_carrier (i : Raw T P) : L.carrier special (marks (L.roof special i)) := by
  rcases i with s|s|⟨i,b,p⟩
  · left
    refine ⟨L.wedge s,⟨s,1,?_⟩,?_,?_⟩
    · simp [flippedCell,swapAt,arc]
    · intro w e
      have k : L.footAtom (L.wall w) ∈ L.wedge s ∧
          L.footAtom (turn (L.wall w)) ∈ L.wedge s := by rw [← e];simp [replaced,arm]
      simp [wedge,footAtom,highAtom] at k
      exact (L.block_ne _).1 (k.1.trans k.2.symm)
    · ext k
      simp only [marks,roof,sector,wedge,Set.image_insert_eq,Set.image_singleton,
        Set.mem_insert_iff,Set.mem_singleton_iff]
      simp [embedAtom,footAtom,highAtom]
      tauto
  · by_cases same : L.mate s = s
    · obtain ⟨w,rfl⟩ := (L.fixed s).mp same
      rw [L.roof_wall]
      exact .inr ⟨_,L.exit_street special _⟩
    · rw [L.roof_flip special same]
      left
      refine ⟨L.mirror s,⟨s,0,?_⟩,?_,?_⟩
      · simp [flippedCell,swapAt,same]
      · intro w e
        apply mirror_one (L := L) (s := L.wall w) (j := s)
        rw [← e]
        simp [replaced,arm]
      ext k
      simp [marks,flip,mirror,embedAtom,footAtom,highAtom]
      tauto
  · exact .inr ⟨_,L.notch_street special i b p⟩

theorem hole_carrier (d : Old T P) : L.carrier special (hole V d) := by
  rcases d with (t|p)|p
  · refine .inl ⟨eye V (0,t),⟨(0,t),2,?_⟩,?_,?_⟩
    · simp [flippedCell,swapAt,arc]
    · intro w e
      have k : L.footAtom (L.wall w) ∈ eye V (0,t) := by rw [← e];simp [replaced,arm]
      simp [eye,footAtom,highAtom] at k
    · rw [eye,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
      rfl
  · exact .inr ⟨_,L.hole_street special false p⟩
  · exact .inr ⟨_,L.hole_street special true p⟩

variable {L special}
variable {low : V → V2} {u : Side T → V2} {mouth : Bool → P → Bool → V2} {N : Bool × P → V2}
variable {S R : Set (Corner V T P)}

theorem Court.all (g : L.Court special low u mouth) (v : L.Streets special low u mouth N)
    (p : L.carrier special S) (q : L.carrier special R) : Meet (placeAt low u mouth N) S R := by
  rcases p with ⟨A,k,dis,rfl⟩|⟨a,t⟩ <;> rcases q with ⟨B,m,away,rfl⟩|⟨d,y⟩
  · exact g.preserved k m
  · exact (g.single_wall (v.wall_piece y) k (dis d)).symm
  · exact g.single_wall (v.wall_piece t) m (away a)
  · by_cases eq : a = d
    · subst d;exact v.same_wall t y
    exact g.two_walls (v.wall_piece t) (v.wall_piece y) eq

theorem Court.triangles (g : L.Court special low u mouth) (v : L.Streets special low u mouth N)
    (i j : Raw T P) (b c : Bool) :
    Meet (placeAt low u mouth N) (marks ((L.roof special i).order b))
      (marks ((L.roof special j).order c)) := by
  rw [marks_order,marks_order]
  exact g.all v (L.roof_carrier special _) (L.roof_carrier special _)

end VertexDecision.Cap.Outline

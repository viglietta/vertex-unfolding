import VertexDecision.BaseDegree

noncomputable section
namespace VertexDecision.Cap.Outline
open scoped Classical

variable {V T P : Type} (L : Outline V T P) (special : P)

theorem high_degree (z : High T P) :
    Few (fun i => L.uses special i (.inr z)) 10 := by
  have asked : Few (fun i => (L.roof special i).asks z) 4 := by
    refine ⟨L.guide special z,?_,fun i e => L.covers special i z e⟩
    rcases z with ⟨i,(t|p)|p⟩
    · exact L.hub_budget special (i,t)
    · exact (L.slot_budget special false p i).trans (by decide)
    · exact (L.slot_budget special true p i).trans (by decide)
  let part (d : Fin 3 × Bool × P) := hub (L.wall (host special d.2.1 d.2.2)) = z
  have six : Few (fun _ : Fin 3 × Bool => True) 6 := by
    simpa using Few.total (fun _ : Fin 3 × Bool => True)
  have hit : Few part 6 := by
    apply six.inject (fun d => (d.1,d.2.1)) (fun _ _ => trivial)
    rintro ⟨i,b,p⟩ ⟨j,c,q⟩ u v eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have t : host special b p = host special b q :=
      L.wall_injective (hub_inj (u.trans v.symm))
    unfold host at t
    split at t <;> split at t <;> simp_all
  have rest : Few (fun i => (L.roof special i).c = .inr z) 6 := by
    apply hit.map (fun d => .inr (.inr d))
    rintro (s|s|⟨i,b,p⟩) h
    · contradiction
    · by_cases e : L.mate s = s
      · obtain ⟨w,rfl⟩ := (L.fixed _).mp e
        rw [L.roof_wall] at h
        contradiction
      · rw [L.roof_flip special e] at h
        contradiction
    · refine ⟨(i,b,p),?_,rfl⟩
      rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
      · by_cases e : b = true ∧ p ≠ special
        · simpa [roof,notch,entryFan,e] using h
        · simp [roof,notch,entryFan,e] at h
      · exact Sum.inr.inj h
      · exact Sum.inr.inj h
  apply (asked.either rest).of_imp
  rintro i (e|e|e)
  · exact .inl (.inl (Sum.inr.inj e.symm))
  · exact .inl (.inr (Sum.inr.inj e.symm))
  · exact .inr e.symm

variable [Fintype P]

theorem low_degree (v : V) (val : Few (fun s => L.base s = v) 40) :
    Few (fun i => L.uses special i (.inl v)) 81 := by
  have first : Few (fun i : Raw T P => ∃ s, L.base s = v ∧ .inl s = i) 40 :=
    val.map Sum.inl (fun _ h => h)
  have second : Few (fun i => ∃ s, L.base s = v ∧ L.beginAt special s = i) 40 :=
    val.map (L.beginAt special) (fun _ h => h)
  have last : Few (fun i : Raw T P =>
      ∃ w, L.base (turn (L.wall w)) = v ∧ atSide (L.wall w) = i) 1 := by
    apply Few.one
    rintro _ _ ⟨w,h,rfl⟩ ⟨w',k,rfl⟩
    rw [L.follow] at h k
    have e : w=w' := L.perm.injective (L.unique (h.trans k.symm))
    rw [e]
  apply ((first.either second).either last).of_imp
  rintro (s|s|⟨i,b,p⟩) h
  · rcases h with e|e|e <;> try contradiction
    exact .inl (.inl ⟨s,Sum.inl.inj e.symm,rfl⟩)
  · by_cases u : L.mate s = s
    · obtain ⟨w,rfl⟩ := (L.fixed _).mp u
      rw [uses,L.roof_wall] at h
      rcases h with e|e|e <;> try contradiction
      exact .inr ⟨w,Sum.inl.inj e.symm,rfl⟩
    · rw [uses,L.roof_flip special u] at h
      rcases h with e|e|e <;> try contradiction
      exact .inl (.inr ⟨s,Sum.inl.inj e.symm,by rw [beginAt,dite_eq_right u]⟩)
  · rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
    · by_cases e : b = true ∧ p ≠ special
      · simp [uses,roof,notch,entryFan,e,Triangle.has] at h
      · simp [uses,roof,notch,entryFan,e,Triangle.has] at h
        refine .inl (.inr ⟨L.wall (host special b p),h.symm,?_⟩)
        rw [begin_wall]
        cases b
        · rfl
        · have g : p=special := by simpa using e
          simp [host,start,g]
    · simp [uses,roof,notch,Triangle.has] at h
    · simp [uses,roof,notch,Triangle.has] at h

end VertexDecision.Cap.Outline

import VertexDecision.ShortDegree

noncomputable section
namespace VertexDecision.Cap.Outline
open Patch
open scoped Classical
set_option synthInstance.maxSize 8192

variable {V T P : Type} [Fintype P] {r : T} (L : Outline V T P) (special : P)

theorem low_count {k : ℕ} (v : V) (val : Few (fun s => L.base s = v) k) :
    Few (fun i => L.uses special i (.inl v)) (k+k+1) := by
  have first : Few (fun i : Raw T P => ∃ s, L.base s = v ∧ .inl s = i) k :=
    val.map Sum.inl (fun _ h => h)
  have second : Few (fun i => ∃ s, L.base s = v ∧ L.beginAt special s = i) k :=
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

variable (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool)

theorem low_regular (v : V) (val : Few (fun s => L.base s = v) 6)
    (w : P) (eq : L.base (L.wall (some w)) = v) :
    Few (fun f => L.holds special sel order f (.inl v)) 25 := by
  let j : Join r P := .inr w
  let a := chosen sel j
  have h : L.uses special a (.inl v) := by
    change (L.roof special (.inr (.inr (0,false,w)))).has _
    rw [L.roof_start,eq]
    exact .inr (.inr rfl)
  have u : Few (fun i => L.uses special i (.inl v) ∧ i ≠ a) 12 := by
    obtain ⟨s,b,m⟩ := L.low_six special v val
    refine ⟨s.erase a,?_,fun i k => Finset.mem_erase.mpr ⟨k.2,m _ k.1⟩⟩
    rw [Finset.card_erase_of_mem (m _ h)]
    omega
  have rest : Few (fun f => L.holds special sel order f (.inl v) ∧ source sel f ≠ a) 24 := by
    apply u.fiber (m:=2) (source sel)
      (fun _ k => ⟨L.project special sel order (x:=.inl v) k.1,k.2⟩)
    intro i
    exact (L.few_at_source special sel order (.inl v) i).of_imp (fun _ t => ⟨t.1.1,t.2⟩)
  have one : Few (fun f => source sel f = a) 1 :=
    Few.one (fun _ _ b c => (source_intact sel (j:=j) b).trans (source_intact sel c).symm)
  apply (rest.either one).of_imp
  intro f t
  by_cases q : source sel f = a
  · exact .inr q
  exact .inl ⟨t,q⟩

theorem low_short (v : V) (val : Few (fun s => L.base s = v) 3) :
    Few (fun f => L.holds special sel order f (.inl v)) 14 :=
  (L.low_count special v val).fiber (source sel)
    (fun _ g => L.project special sel order (x:=.inl v) g)
    (L.few_at_source special sel order (.inl v))

end VertexDecision.Cap.Outline

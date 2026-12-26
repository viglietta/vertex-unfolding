import VertexDecision.ShortDegreeOutline
import VertexDecision.VertexDegree

noncomputable section
namespace VertexDecision.Cap.Outline
open scoped Classical
open Patch
set_option synthInstance.maxSize 8192

variable {V T P : Type} {r : T} (L : Outline V T P) (special : P)
    (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool)

theorem hub_count (z : High T P) :
    (∃ p, hub (L.wall (some p)) = z ∧ Few (fun i => L.uses special i (.inr z)) 9) ∨
    Few (fun i => L.uses special i (.inr z)) 6 := by
  have asked : Few (fun i => (L.roof special i).asks z) 4 := by
    refine ⟨L.guide special z,?_,fun i e => L.covers special i z e⟩
    rcases z with ⟨i,(t|p)|p⟩
    · exact L.hub_budget special (i,t)
    · exact (L.slot_budget special false p i).trans (by decide)
    · exact (L.slot_budget special true p i).trans (by decide)
  let part (d : Fin 3 × Bool × P) := hub (L.wall (host special d.2.1 d.2.2)) = z ∧
    (d.1,d.2.1) ≠ ((0:Fin 3),false) ∧ (d.1=0 → d.2.2≠special)
  have rest {m : ℕ} (few : Few part m) : Few (fun i => L.uses special i (.inr z)) (4+m) := by
    have hit : Few (fun i => (L.roof special i).c = .inr z) m := by
      apply few.map (fun d => .inr (.inr d))
      rintro (s|s|⟨i,b,p⟩) h
      · contradiction
      · by_cases e : L.mate s = s
        · obtain ⟨w,rfl⟩ := (L.fixed _).mp e
          rw [L.roof_wall] at h
          contradiction
        · rw [L.roof_flip special e] at h
          contradiction
      · refine ⟨(i,b,p),?_,rfl⟩
        rcases Short.three i with rfl|rfl|rfl
        · by_cases e : b = true ∧ p ≠ special
          · refine ⟨?_,by simp [e.1,e.2]⟩
            simpa [roof,notch,entryFan,e] using h
          · simp [roof,notch,entryFan,e] at h
        · exact ⟨Sum.inr.inj h,by simp⟩
        · exact ⟨Sum.inr.inj h,by simp⟩
    apply (asked.either hit).of_imp
    rintro i (e|e|e)
    · exact .inl (.inl (Sum.inr.inj e.symm))
    · exact .inl (.inr (Sum.inr.inj e.symm))
    · exact .inr e.symm
  by_cases h : ∃ p, hub (L.wall (some p)) = z
  · obtain ⟨p,e⟩ := h
    refine .inl ⟨p,e,rest (m:=5) ?_⟩
    have five : Few (fun u : Fin 3 × Bool => u ≠ (0,false)) 5 := by
      refine ⟨Finset.univ.erase (0,false),?_,fun _ h => Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    apply five.inject (fun x => (x.1,x.2.1)) (fun _ h => h.2.1)
    rintro ⟨i,b,a⟩ ⟨j,c,q⟩ u v eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have t : host special b a = host special b q :=
      L.wall_injective (hub_inj (u.1.trans v.1.symm))
    unfold host at t
    split at t <;> split at t <;> simp_all
  · right
    apply rest (m:=2)
    have k (x : Fin 3 × Bool × P) (g : part x) : x.2=(true,special) := by
      rcases x with ⟨i,b,p⟩
      have a : hub (L.wall (host special b p)) = z := g.1
      unfold host at a
      split at a
      · rename_i u
        exact Prod.ext u.1 u.2
      · exact (h ⟨_,a⟩).elim
    have two : Few (fun _ : Bool => True) 2 := by simpa using Few.total (fun _ : Bool => True)
    have alt (x : Fin 3 × Bool × P) (e : part x) : x.1 ≠ 0 := by
      intro a
      have j := k _ e
      exact e.2.2 a (congrArg Prod.snd j)
    exact two.inject (fun d => decide (d.1=1)) (fun _ _ => trivial) (by
      intro x y p q u
      have a := alt _ p
      have b := alt _ q
      refine Prod.ext ?_ ((k _ p).trans (k _ q).symm)
      rcases Short.three x.1 with g|g|g <;> rcases Short.three y.1 with f|f|f <;>
        simp [g,f] at * )

theorem old_high (z : High T P) :
    let x : Vertex V P sel := corner (.inr z)
    Few (fun f => L.holds special sel order f x) 17 ∧
    (∀ w, ¬L.top special sel w (.inl x)) ∨
    Few (fun f => L.holds special sel order f x) 12 := by
  let x : Vertex V P sel := corner (.inr z)
  rcases L.hub_count special z with ⟨p,e,g⟩|g
  · left
    constructor
    · let j : Join r P := .inr p
      let a := chosen sel j
      have h : L.uses special a (.inr z) := by
        rw [← e]
        change (L.roof special (.inr (.inr (0,false,p)))).has _
        rw [L.roof_start]
        exact .inl rfl
      have u : Few (fun i => L.uses special i (.inr z) ∧ i ≠ a) 8 := by
        obtain ⟨s,b,m⟩ := g
        refine ⟨s.erase a,?_,fun i k => Finset.mem_erase.mpr ⟨k.2,m _ k.1⟩⟩
        rw [Finset.card_erase_of_mem (m _ h)]
        omega
      have w : Few (fun f => L.holds special sel order f x ∧ source sel f ≠ a) 16 := by
        apply u.fiber (m:=2) (source sel) (fun _ k => ⟨L.project special sel order k.1,k.2⟩)
        intro i
        exact (L.few_at_source special sel order x i).of_imp (fun _ t => ⟨t.1.1,t.2⟩)
      have one : Few (fun f => source sel f = a) 1 :=
        Few.one (fun _ _ b c => (source_intact sel (j:=j) b).trans (source_intact sel c).symm)
      apply (w.either one).of_imp
      intro f t
      by_cases q : source sel f = a
      · exact .inr q
      · exact .inl ⟨t,q⟩
    · rw [← e]
      rintro w (h|h|⟨b,q,i,_,_,h⟩)
      · cases Sum.inl.inj h
      · cases Sum.inl.inj h
      · exact Cap.hub_slot (L.wall (some p)) b q i (Sum.inr.inj (corner_injective (Sum.inl.inj h)))
  · right
    exact g.fiber (source sel) (fun _ h => L.project special sel order h)
      (L.few_at_source special sel order _)

theorem high_split (i : Fin 3) (d : UnitDisk P sel) :
    let x : Vertex V P sel := .inr (i,d)
    Few (fun f => L.holds special sel order f x) 17 ∧
    (∀ w, ¬L.top special sel w (.inl x)) ∨
    Few (fun f => L.holds special sel order f x) 12 := by
  have new (k : Row) (c : Ordinary P sel) :
      Few (fun f => L.holds special sel order f (.inr (i,Patch.tag k c))) 12 := by
    apply (L.few_at_source special sel order (.inr (i,Patch.tag k c)) c.val).weaken (by decide)
      |>.of_imp
    exact fun _ h => ⟨h,L.only_cell special sel order h⟩
  rcases d with (k|c|c|c)|c|c
  · exact L.old_high special sel order (i,k)
  · exact .inr (new 0 c)
  · exact .inr (new 1 c)
  · exact .inr (new 2 c)
  · exact .inr (new 3 c)
  · exact .inr (new 4 c)

variable [Fintype P]

theorem low_six (v : V) (val : Few (fun s => L.base s = v) 6) :
    Few (fun i => L.uses special i (.inl v)) 13 := by
  have first : Few (fun i : Raw T P => ∃ s, L.base s = v ∧ .inl s = i) 6 :=
    val.map Sum.inl (fun _ h => h)
  have second : Few (fun i => ∃ s, L.base s = v ∧ L.beginAt special s = i) 6 :=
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

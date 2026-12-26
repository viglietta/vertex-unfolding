import VertexDecision.SlotRoad

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Slice

variable {V T P : Type} (L : Outline V T P) (special : P) (w : Option P)
variable (i j : Stop)

def localCell (S : Set (Corner V T P)) : Prop :=
  match i,j with
  | .inr (b,false), .inr (_,true) =>
    Slice.Star (L.stop special w i) (L.stop special w j) (L.wallPeak w)
      (.inr (Cap.slot b (w.getD special) 1)) S
  | _,_ => S = L.parent special w i j

def onStreet (S : Set (Corner V T P)) :=
  ∃ i j, Road special w i j ∧ L.localCell special w i j S

variable {L special w i j} {k t : Stop}
variable {low : V → V2} {u : Side T → V2} {mouth : Bool → P → Bool → V2} {N : Bool × P → V2}
variable {S R : Set (Corner V T P)}
local notation "Y" => placeAt low u mouth N

theorem Road.shapes (st : L.Streets special low u mouth N)
    (p : Road special w i j) :
    (∀ S, L.localCell special w i j S → S = L.parent special w i j) ∨
    ∃ x, Cell.Fan (Y x) (Y (L.stop special w i)) (Y (L.stop special w j)) (Y (L.wallPeak w)) ∧
      ∀ S, L.localCell special w i j S →
        Slice.Star (L.stop special w i) (L.stop special w j) (L.wallPeak w) x S := by
  rcases i with a|⟨b,l⟩
  · exact .inl (fun _ h => h)
  cases l
  · have e : j = .inr (b,true) := by
      have tight := p.tight (.inr (b,true)) p.fromOn (by cases b <;> decide)
      exact stop_inj (le_antisymm tight ((by decide : ∀ b j, rankStop (.inr (b,false)) < rankStop j →
        rankStop (.inr (b,true)) ≤ rankStop j) _ _ p.strict))
    subst j
    refine .inr ⟨.inr (Cap.slot b (w.getD special) 1),?_,fun _ h => h⟩
    have key : host special b (w.getD special) = w := p.fromOn
    have ok := st.notch b (w.getD special)
    unfold wallHub at ok
    rw [key] at ok
    simp only [placeAt,stop,Sum.elim_inr,highAt_slot,slotPlan,wallPeak,highAt_hub,
      Bool.false_eq_true,ite_false,ite_true]
    exact ok
  exact .inl (fun _ h => h)

namespace Streets
variable (st : L.Streets special low u mouth N)
include st

theorem positive (p : Road special w i j) :
    0 < Cell.turn (Y (L.wallPeak w)) (Y (L.stop special w i)) (Y (L.stop special w j)) :=
  st.ranked _ _ _ p.fromOn p.toOn p.strict

theorem proper (p : Road special w i j) : Proper Y (L.parent special w i j) := by
  refine ⟨_,_,_,rfl,?_⟩
  rw [← Cell.rotate]
  exact (st.positive p).ne'

theorem smaller (p : Road special w i j) (e : L.localCell special w i j S) :
    Subdivide Y (L.parent special w i j) S := by
  rcases p.shapes st with h|⟨x,f,g⟩
  · rw [h S e]
    exact fun _ a => .inl a
  exact Star.refines f (g _ e)

theorem earlier (p : Road special w i j) (q : Road special w k t)
    (m : L.localCell special w i j S) (n : L.localCell special w k t R)
    (le : rankStop j ≤ rankStop k) : Meet Y S R := by
  have sep := ordered_fan (st.positive p) (st.positive q)
    (le.eq_or_lt.imp (fun e => congrArg (L.stop special w) (stop_inj e))
      (fun e => st.ranked _ _ _ p.toOn q.fromOn e))
    (st.ranked _ _ _ p.toOn q.toOn (le.trans_lt q.strict))
  exact (st.smaller p m).meet (st.smaller q n) (st.proper p) (st.proper q) sep.2 sep.1

theorem same_wall (a : L.onStreet special w S) (b : L.onStreet special w R) : Meet Y S R := by
  obtain ⟨i,j,p,m⟩ := a
  obtain ⟨k,t,q,n⟩ := b
  rcases p.comparable q with u|u|⟨rfl,rfl⟩
  · exact st.earlier p q m n u
  · exact (st.earlier q p n m u).symm
  rcases p.shapes st with v|⟨x,f,g⟩
  · rw [v S m,v R n]
    exact Meet.refl _ _
  exact Star.meet f (g S m) (g R n)

omit st in
private theorem mouth_stop {b : Bool} {p : P} (e : host special b p = w) (i : Bool) :
    Y (L.stop special w (.inr (b,i))) = mouth b p i := by
  have k : w.getD special = p := by rw [← e,host_val]
  cases i <;> simp [placeAt,stop,highAt_slot,k,slotPlan]

theorem visible :
    View (low (L.startAt w)) (low (L.endAt w)) (u (L.wall w)) (samples special mouth w) := by
  refine ⟨?_,?_,?_⟩
  · rw [Cell.rotate,Cell.rotate]
    exact st.ranked w (.inl false) (.inl true) trivial trivial (by decide)
  · rintro _ ⟨b,p,i,e,rfl⟩
    rw [← mouth_stop (L := L) (low := low) (u := u) (N := N) (mouth := mouth) e i]
    exact st.ranked w (.inl false) (.inr (b,i)) trivial
      (by simp [enabled,← e,host_val]) (by cases b <;> cases i <;> decide)
  · rintro _ ⟨b,p,i,e,rfl⟩
    rw [← mouth_stop (L := L) (low := low) (u := u) (N := N) (mouth := mouth) e i,Cell.rotate]
    exact st.ranked w (.inr (b,i)) (.inl true)
      (by simp [enabled,← e,host_val]) trivial (by cases b <;> cases i <;> decide)

theorem wall_piece (p : L.onStreet special w S) : L.inWall special low u mouth N S w := by
  obtain ⟨i,j,r,m⟩ := p
  let A := low (L.startAt w)
  let B := low (L.endAt w)
  let U := u (L.wall w)
  let M := samples special mouth w
  let H := Hood A B U M
  have old (d : Stop) (ad : enabled special w d) :
      Y (L.stop special w d) ∈ H := by
    rcases d with (b|⟨b,q⟩)
    · cases b
      · exact .inl (by simp [A,placeAt,stop])
      · exact .inl (by simp [B,placeAt,stop])
    · exact .inr ⟨b,w.getD special,q,ad,(mouth_stop (L := L) (low := low) (u := u) (N := N) (mouth := mouth) ad q).symm⟩
  have s : Y '' L.parent special w i j ⊆ H := by
    rintro _ ⟨x,h,rfl⟩
    simp only [parent,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with eq|eq|eq <;> subst x
    · exact old _ r.fromOn
    · exact old _ r.toOn
    · exact .inl (by simp [U,placeAt,wallPeak,highAt_hub])
  refine ⟨projectAtom _ _ _ _,st.visible,?_⟩
  intro x hx
  have side (d : Stop) (ad : enabled special w d) (e : L.stop special w d = x) :
      (∃ l ∈ L.replaced w, embedAtom l = x) ∨ Y x ∈ M := by
    subst x
    rcases d with a|⟨b,q⟩
    · cases a
      · exact .inl ⟨L.footAtom (L.wall w),by simp [replaced,arm],rfl⟩
      · exact .inl ⟨L.footAtom (turn (L.wall w)),by simp [replaced,arm],rfl⟩
    exact .inr ⟨b,w.getD special,q,ad,(mouth_stop (L := L) (low := low) (u := u) (N := N) (mouth := mouth) ad q).symm⟩
  have either : x ∈ L.parent special w i j ∨
      Cell.Fan (Y x) (Y (L.stop special w i)) (Y (L.stop special w j)) (Y (L.wallPeak w)) := by
    rcases r.shapes st with single|⟨z',fan,star⟩
    · exact .inl (single S m ▸ hx)
    by_cases e : x = z'
    · exact .inr (e.symm ▸ fan)
    left
    have localS := star _ m
    rcases localS with rfl|rfl|rfl <;> simp [parent] at hx ⊢ <;> tauto
  have v := st.visible (w := w)
  rcases either with e|fan
  · simp only [parent,Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases e with eq|eq|eq
    · rcases side _ r.fromOn eq.symm with k|k
      · exact .inl k
      exact .inr ⟨subset_convexHull _ _ (Or.inr k),v.left _ k,v.right _ k⟩
    · rcases side _ r.toOn eq.symm with k|k
      · exact .inl k
      exact .inr ⟨subset_convexHull _ _ (Or.inr k),v.left _ k,v.right _ k⟩
    · exact .inl ⟨highAtom V (L.wall w),by simp,eq.symm⟩
  have h₁ : Y x ∈ convexHull ℝ (Y '' L.parent special w i j) := by
    simp only [parent,Set.image_insert_eq,Set.image_singleton]
    exact interior_subset fan.interior
  have cont := convexHull_mono s h₁
  have fl (d : Stop) (e : enabled special w d) : 0 ≤ Cell.turn U A (Y (L.stop special w d)) ∧
      (0 < Cell.turn U A (Y (L.stop special w d)) ∨ d = .inl false) := by
    by_cases h : d = .inl false
    · subst d; exact ⟨(Slice.finish U A).ge,.inr rfl⟩
    have pos := st.ranked w (.inl false) d trivial e
      ((by decide : ∀ d, d ≠ .inl false → rankStop (.inl false) < rankStop d) _ h)
    exact ⟨pos.le,.inl pos⟩
  have fr (d : Stop) (e : enabled special w d) : 0 ≤ Cell.turn B U (Y (L.stop special w d)) ∧
      (0 < Cell.turn B U (Y (L.stop special w d)) ∨ d = .inl true) := by
    by_cases h : d = .inl true
    · subst d; exact ⟨(Slice.start B U).ge,.inr rfl⟩
    have pos := st.ranked w d (.inl true) e trivial
      ((by decide : ∀ d, d ≠ .inl true → rankStop d < rankStop (.inl true)) _ h)
    rw [Cell.rotate]
    exact ⟨pos.le,.inl pos⟩
  have ne : i ≠ j := fun t => r.strict.ne (congrArg _ t)
  right
  refine ⟨cont,?_,?_⟩
  · have l := fl i r.fromOn
    have k := fl j r.toOn
    exact Patch.lens (through U A) fan.inside l.1 k.1 (Slice.start _ _).ge
      (by rcases l.2 with h|e;exact .inl h;right;left;exact k.2.resolve_right (fun q => ne (e.trans q.symm)))
  · have l := fr i r.fromOn
    have k := fr j r.toOn
    exact Patch.lens (through B U) fan.inside l.1 k.1 (Slice.finish _ _).ge
      (by rcases l.2 with h|e;exact .inl h;right;left;exact k.2.resolve_right (fun q => ne (e.trans q.symm)))

end Streets
end VertexDecision.Cap.Outline

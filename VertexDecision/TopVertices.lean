import VertexDecision.Cladding

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Patch Separation
open Flare.Sections (Form)
open scoped Classical

variable {V T P : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool)

def fresh (c : Ordinary P sel) (m : Row) (k : Fin 3) : Vertex V P sel := .inr (k,Patch.tag m c)

theorem source_cases (x : Vertex V P sel) : (∃ a, x = corner a) ∨
    ∃ c m k, x = fresh sel c m k := by
  rcases x with a|⟨k,(d|c|c|c)|c|c⟩
  · exact .inl ⟨.inl a,rfl⟩
  · exact .inl ⟨.inr (k,d),rfl⟩
  · exact .inr ⟨c,0,k,rfl⟩
  · exact .inr ⟨c,1,k,rfl⟩
  · exact .inr ⟨c,2,k,rfl⟩
  · exact .inr ⟨c,3,k,rfl⟩
  · exact .inr ⟨c,4,k,rfl⟩

theorem old_present (live : Function.Surjective (L.base ∘ L.wall)) (x : Corner V T P) :
    ∃ i, x ∈ marks (L.roof special i) := by
  have slot_exists (k : Fin 3) (b : Bool) (p : P) :
      ∃ i, S b p k ∈ marks (L.roof special i) := by
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl|rfl|rfl
    · exact ⟨.inr (.inr (1,b,p)),.inl rfl⟩
    · exact ⟨.inr (.inr (1,b,p)),.inr (.inl rfl)⟩
    · exact ⟨.inr (.inr (2,b,p)),.inr (.inl rfl)⟩
  rcases x with a|⟨k,(t|p)|p⟩
  · obtain ⟨w,rfl⟩ := live a
    exact ⟨.inl (L.wall w),.inr (.inr rfl)⟩
  · exact ⟨.inl (k,t),.inr (.inl rfl)⟩
  · exact slot_exists k false p
  exact slot_exists k true p

variable {L special sel order} {v : Corner V T P → V3} {R : Cladding P sel}

namespace Decked
variable (g : L.Decked special sel order v R)
include g

theorem protect {c : Ordinary P sel} {l : Form}
    (on : ∀ i ∈ marks (L.roof special c.val), 0 ≤ l.atPt (v i))
    (up : 0 < l.atPt (R.frame c).D) (m : Row) (k : Fin 3) :
    0 < l.atPt (topPos v R (fresh sel c m k)) := by
  rw [fresh,on_mark]
  rw [← marks_order _ (order c)] at on
  apply Frame.tip_positive _ _ _ up (g.short c)
  · rw [g.first]
    exact on _ (.inl rfl)
  · rw [g.second]
    exact on _ (.inr (.inl rfl))
  · rw [g.last]
    exact on _ (.inr (.inr rfl))

theorem mark_inside (c : Ordinary P sel) (m : Row) (k : Fin 3) :
    xy (topPos v R (fresh sel c m k)) ∈ convexHull ℝ (flatPlan v '' marks (L.roof special c.val)) := by
  obtain ⟨i,h⟩ := (by decide : ∀ m : Row, ∀ k : Fin 3, ∃ i, Sum.inr (m,k) ∈ Patch.cycle i) m k
  exact (g.tile (.inr (i,c))).within _ ⟨_,⟨_,h,rfl⟩,rfl⟩

theorem unique_parent (c : Ordinary P sel) (m : Row) (k : Fin 3) {i : Raw T P}
    (inside : xy (topPos v R (fresh sel c m k)) ∈ convexHull ℝ (flatPlan v '' marks (L.roof special i))) :
    c.val = i := by
  by_contra no
  let S := marks (L.roof special c.val)
  let Q := marks (L.roof special i)
  have ne : ¬S ⊆ Q := fun sub => no (L.raw_inclusion special fun _ h => sub h)
  obtain ⟨a,ha,b⟩ := Set.not_subset.mp ne
  obtain ⟨l,pl,key⟩ := (g.tile (.inr (0,c))).mask Q
  have all (j) (hj : j ∈ S) : 0 ≤ l.atPt (v j) := by rw [key j hj];split <;> simp
  have pos : 0 < l.atPt (v a) := by rw [key a ha,ite_eq_right b]; norm_num
  have apex : 0 < l.atPt (R.frame c).D := by
    rw [← show marks (L.roof special c.val) = S from rfl,← marks_order _ (order c)] at all ha
    apply (g.inside c).2 l pl
    · rw [g.first]; exact all _ (.inl rfl)
    · rw [g.second]; exact all _ (.inr (.inl rfl))
    · rw [g.last]; exact all _ (.inr (.inr rfl))
    rw [g.first,g.second,g.last]
    change a = .inr (L.arranged special sel order c).a ∨
      a = .inr (L.arranged special sel order c).b ∨ a = (L.arranged special sel order c).c at ha
    rcases ha with rfl|rfl|rfl <;> tauto
  have bound : 0 ≤ -lifted l (xy (topPos v R (fresh sel c m k))) := by
    apply (Slice.high _ (Slice.neg (lifted_flat l)) _ Set.univ _
      (g.meet _ _ _ (g.mark_inside c m k) inside)).1
    rintro _ ⟨j,⟨u,t⟩,rfl⟩
    refine ⟨?_,fun _ => Set.mem_univ _⟩
    unfold flatPlan
    rw [lifted_xy pl,key j u,ite_eq_left t]
    simp
  rw [lifted_xy pl] at bound
  exact (g.protect all apex m k).not_ge (neg_nonneg.mp bound)

theorem fresh_ne (live : Function.Surjective (L.base ∘ L.wall)) (c : Ordinary P sel)
    (m : Row) (k : Fin 3) (x : Corner V T P) :
    topPos v R (fresh sel c m k) ≠ v x := by
  intro e
  obtain ⟨i,a⟩ := L.old_present special live x
  have y := g.unique_parent c m k (i := i) (by
    rw [e]
    exact subset_convexHull ℝ _ ⟨_,a,rfl⟩)
  subst i
  obtain ⟨j,rfl⟩ := (orig_iff (L.roof special c.val) (order c) x).mpr a
  have eq : R.loc c (.inr (m,k)) = R.loc c (.inl j) := by
    unfold fresh at e
    rw [← g.on_stamp c (.inl j),← on_mark v R m c k,e]
    exact (on_corner _ _ _).symm
  cases (g.good c).distinct eq

theorem distinct (live : Function.Surjective (L.base ∘ L.wall)) (inj : Function.Injective v) :
    Function.Injective (topPos v R) := by
  intro x y eq
  rcases source_cases sel x with ⟨a,rfl⟩|⟨c,m,k,rfl⟩ <;>
    rcases source_cases sel y with ⟨b,rfl⟩|⟨j,n,q,rfl⟩
  · rw [on_corner,on_corner] at eq
    exact congrArg _ (inj eq)
  · rw [on_corner] at eq
    exact (g.fresh_ne live j n q a eq.symm).elim
  · rw [on_corner] at eq
    exact (g.fresh_ne live c m k b eq).elim
  · have t : c = j := Subtype.ext (g.unique_parent c m k (i := j.val) (eq.symm ▸ g.mark_inside j n q))
    subst j
    rw [fresh,fresh,on_mark,on_mark] at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj ((g.good c).distinct eq))
    rfl

end Decked
end VertexDecision.Cap.Outline

import VertexDecision.HingeFormula

noncomputable section
namespace VertexDecision.ETR.Hinge
open Flare Rim Relation
open scoped Classical

variable {F V : Type}

private theorem footprint {p : V → V3} {u : F → V → Prop} (z : F → V → V2)
    (G : F → V3 → V2) (ok : ∀ f i, G f (p i) = z f i) (f : F) :
    polygon (FaceOn p u f) (G f) = convexHull ℝ (corners u z f) := by
  unfold polygon
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,(ok f i).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,ok f i⟩

theorem witness [Fintype F] {p : V → V3} {u : F → V → Prop} {root : F}
    {z : F → V → V2} {r : F → ℝ} (inj : Function.Injective p)
    (valid : Conditions p u root z r) :
    ∃ d : Development (FaceOn p u), d.connected ∧ ∀ f i, d.place f (p i) = z f i := by
  let G : F → V3 → V2 := fun f x => if e : ∃ i, p i = x then z f e.choose else 0
  have ok (f : F) (i : V) : G f (p i) = z f i := by
    have e : ∃ j, p j = p i := ⟨i,rfl⟩
    simp only [G,dite_eq_left e,inj (Classical.choose_spec e)]
  refine ⟨⟨G,?_,?_,contact u z,?_⟩,?_,ok⟩
  · rintro f _ _ ⟨i,a,rfl⟩ ⟨j,b,rfl⟩
    rw [ok,ok]
    exact valid.1 f i j a b
  · intro f h ne
    rw [footprint z G ok f,footprint z G ok h]
    exact (separation_iff _ _).mpr (valid.2.1 f h ne)
  · rintro f h ⟨i,a,b,e⟩
    exact ⟨p i,⟨i,a,rfl⟩,⟨i,b,rfl⟩,by rw [ok,ok,e]⟩
  · apply connected_of_parents (contact u z) _ valid.2.2
    rintro f h ⟨i,a,b,e⟩
    exact ⟨i,b,a,e.symm⟩

theorem model {p : V → V3} {u : F → V → Prop} {root : F}
    (d : Development (FaceOn p u)) {j : V → F → F → Prop}
    (avail : ∀ i f h, j i f h → Dilation.coincidences d i f h)
    {r : F → ℝ} (par : Parents (step j) root r) :
    Conditions p u root (fun f i => d.place f (p i)) r := by
  let z := fun f i => d.place f (p i)
  refine ⟨?_,?_,?_⟩
  · intro f i k a b
    exact d.rigid _ _ _ ⟨i,a,rfl⟩ ⟨k,b,rfl⟩
  · intro f h ne
    apply (separation_iff _ _).mp
    have ok (f i) : d.place f (p i) = z f i := rfl
    rw [← footprint z d.place ok f,← footprint z d.place ok h]
    exact d.apart f h ne
  · intro f
    rcases par f with e|⟨h,lt,i,a|a⟩
    · exact .inl e
    · exact .inr ⟨h,lt,i,avail _ _ _ a⟩
    obtain ⟨u,v,e⟩ := avail _ _ _ a
    exact .inr ⟨h,lt,i,v,u,e.symm⟩

def assign (z : F → V → V2) (r : F → ℝ) (n : F → F → V2) (t : F → F → ℝ)
    (j : V → F → F → Prop) : Labels F V → ℝ
  | .inl (.inl (f,i,false)) => (z f i).1
  | .inl (.inl (f,i,true)) => (z f i).2
  | .inl (.inr (.inl f)) => r f
  | .inl (.inr (.inr (f,h,k))) =>
    if k = 0 then (n f h).1 else if k = 1 then (n f h).2 else t f h
  | .inr (i,f,h) => if j i f h then 1 else 0

theorem assign_active (z : F → V → V2) (r : F → ℝ) (n : F → F → V2) (t : F → F → ℝ)
    (j : V → F → F → Prop) (i : V) (f h : F) :
    0 < assign z r n t j (.inr (i,f,h)) ↔ j i f h := by
  by_cases e : j i f h <;> simp [assign,e]

variable [DecidableEq F] [DecidableEq V] (fs : List F) (vs : F → List V) (pos : V → Point)
    (root : F) {adj : V → V → Prop} {tab : Table F V}
    (full : ∀ f, f ∈ fs) (good : Faithful (uses vs) adj tab)
include full good

theorem sound [Fintype F] (inj : Function.Injective (spatial ∘ pos))
    (w : Labels F V → ℝ) (sat : (build fs vs pos root tab).eval w) :
    Opens (spatial ∘ pos) (uses vs) adj := by
  rw [build,Formula.eval,Formula.eval_mapVars,Formula.eval,compile_spec vs _ fs full,
    rooted_iff vs _ fs full,checks_iff vs _ fs full] at sat
  obtain ⟨⟨rigid,sep,con⟩,par,block⟩ := sat
  have c : Conditions (spatial ∘ pos) (uses vs) root (g (w ∘ Sum.inl)) (fun f =>
      (rnk f).eval (w ∘ Sum.inl)) :=
    ⟨rigid,fun f h ne => (pass_iff _ _).mp ⟨_,_,sep f h ne⟩,con⟩
  obtain ⟨d,conn,ok⟩ := witness inj c
  refine ⟨d,conn,active vs w,?_,?_,connected_of_parents _ ?_ par⟩
  · rintro i f h ⟨_,a,b,e⟩
    exact ⟨a,b,by rw [ok,ok,e]⟩
  · rintro i f h a b ⟨x,u,v,_⟩ ⟨y,p,q,_⟩ fa fb ha hb
    exact (good i f h a b u v p q fa fb ha hb).mp (block i f h a b u x y fa fb ha hb)
  · rintro f h ⟨i,o⟩
    exact ⟨i,o.symm⟩

theorem complete (op : Opens (spatial ∘ pos) (uses vs) adj) :
    ∃ w, (build fs vs pos root tab).eval w := by
  obtain ⟨d,_,j,avail,clean,paths⟩ := op
  obtain ⟨r,par⟩ := exists_parents (step j) root (paths root)
  let z := fun f i => d.place f (spatial (pos i))
  have valid : Conditions (spatial ∘ pos) (uses vs) root z r := model d avail par
  have pick (f h : F) : ∃ n t, f ≠ h → Pass n t (corners (uses vs) z f)
      (corners (uses vs) z h) := by
    by_cases e : f = h
    · exact ⟨0,0,fun k => (k e).elim⟩
    obtain ⟨n,t,p⟩ := (pass_iff _ _).mpr (valid.2.1 f h e)
    exact ⟨n,t,fun _ => p⟩
  choose n t pass using pick
  let w := assign z r n t j
  refine ⟨w,?_⟩
  rw [build,Formula.eval,Formula.eval_mapVars,Formula.eval,compile_spec vs _ fs full,
    rooted_iff vs _ fs full,checks_iff vs _ fs full]
  refine ⟨⟨valid.1,pass,valid.2.2⟩,?_,?_⟩
  · have edge (i f h) (e : j i f h) : active vs w i f h :=
      ⟨(assign_active z r n t j i f h).mpr e,avail i f h e⟩
    intro f
    rcases par f with e|⟨h,lt,i,a|a⟩
    · exact .inl e
    · exact .inr ⟨h,lt,i,.inl (edge _ _ _ a)⟩
    exact .inr ⟨h,lt,i,.inr (edge _ _ _ a)⟩
  · intro i f h a b _ x y fa fb ha hb
    have u := (assign_active z r n t j i f h).mp x
    have v := (assign_active z r n t j i a b).mp y
    obtain ⟨u₁,u₂,_⟩ := avail _ _ _ u
    obtain ⟨v₁,v₂,_⟩ := avail _ _ _ v
    exact (good _ _ _ _ _ u₁ u₂ v₁ v₂ fa fb ha hb).mpr (clean i _ _ _ _ u v fa fb ha hb)

theorem correct [Fintype F] (inj : Function.Injective (spatial ∘ pos)) :
    (∃ w, (build fs vs pos root tab).eval w) ↔ Opens (spatial ∘ pos) (uses vs) adj :=
  ⟨fun ⟨w,sat⟩ => sound fs vs pos root full good inj w sat,complete fs vs pos root full good⟩

end VertexDecision.ETR.Hinge

import VertexDecision.FrameRecoverOrbit
import VertexDecision.Topology

namespace VertexDecision.FrameRecover
open Flare Relation VertexDecision.Topology

variable {F V : Type} {u : F → V → Prop} {a : V → V → Prop}

abbrev Pair (F V : Type) := F → V → V × V

structure Ports (D : Direction u a) (b : Pair F V) : Prop where
  out : ∀ {f v}, u f v →
    a v (b f v).1 ∧ u f (b f v).1 ∧ D.forward f v (b f v).1
  incoming : ∀ {f v}, u f v →
    a v (b f v).2 ∧ u f (b f v).2 ∧ ¬ D.forward f v (b f v).2

section

variable (vs : Index V) (u : F → V → Prop) (a : V → V → Prop)
    [∀ f i, Decidable (u f i)] [DecidableRel a]
    (s : F → V → V → Bool)

def corners (f : F) (v : V) : V × V :=
  (vs.pick (fun w => a v w ∧ u f w ∧ s f v w = true),
   vs.pick (fun w => a v w ∧ u f w ∧ s f v w = false))

theorem ports_correct (D : Direction u a)
    (ok : ∀ f i j, a i j → u f i → u f j → (s f i j = true ↔ D.forward f i j))
    (two : ∀ i f, u f i → ExactlyTwo fun j => a i j ∧ u f j) :
    Ports D (corners vs u a s) := by
  have hit {f v} (m : u f v) (b : Bool) :
      ∃ w, a v w ∧ u f w ∧ s f v w = b := by
    obtain ⟨i,j,ne,k⟩ := two v f m
    obtain ⟨vi,fi⟩ := (k i).mpr (.inl rfl)
    obtain ⟨vj,fj⟩ := (k j).mpr (.inr rfl)
    have t := (ok f v i vi m fi).trans
      ((D.through ne vi vj m fi fj).trans (not_congr (ok f v j vj m fj).symm))
    by_cases e : s f v i = b
    · exact ⟨i,vi,fi,e⟩
    exact ⟨j,vj,fj,by cases b <;> cases k₁ : s f v i <;> cases k₂ : s f v j <;>
      simp [k₁,k₂] at e t ⊢⟩
  constructor
  · intro f v fv
    obtain ⟨i,j,w⟩ := vs.picked _ (hit fv true)
    exact ⟨i,j,(ok _ _ _ i fv j).mp w⟩
  intro f v fv
  obtain ⟨i,j,w⟩ := vs.picked _ (hit fv false)
  exact ⟨i,j,fun n => Bool.false_ne_true (w.symm.trans ((ok _ _ _ i fv j).mpr n))⟩

end

variable {D : Direction u a} {b : Pair F V} (c : Ports D b)
include c

theorem Ports.different {f : F} {v : V} (fv : u f v) : (b f v).1 ≠ (b f v).2 :=
  fun e => (c.incoming fv).2.2 (e ▸ (c.out fv).2.2)

theorem Ports.only_in {f : F} {v i : V} (fv : u f v) (fi : u f i)
    (vi : a v i) (back : ¬ D.forward f v i) : i = (b f v).2 := by
  by_contra n
  obtain ⟨t,r,j⟩ := c.incoming fv
  exact back ((D.through n vi t fv fi r).mpr j)

theorem Ports.only_out {f : F} {v i : V} (fv : u f v) (fi : u f i)
    (vi : a v i) (out : D.forward f v i) : i = (b f v).1 := by
  by_contra n
  obtain ⟨t,r,j⟩ := c.out fv
  exact (D.through n vi t fv fi r).mp out j

variable (fs : Index F) [DecidableEq F] [∀ f i, Decidable (u f i)]

omit c in
def rotate (u : F → V → Prop) [∀ f i, Decidable (u f i)] (b : Pair F V) (v : V) (f : F) : F :=
  if u f v then fs.pick (fun g => f ≠ g ∧ u g v ∧ u g (b f v).2) else f

variable [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a)
include h

theorem across {f : F} {v : V} (fv : u f v) :
    f ≠ rotate fs u b v f ∧ u (rotate fs u b v f) v ∧ u (rotate fs u b v f) (b f v).2 := by
  unfold rotate
  rw [ite_eq_left fv]
  apply fs.picked (fun g => f ≠ g ∧ u g v ∧ u g (b f v).2)
  obtain ⟨i,j,n,e⟩ := h.closed v _ (c.incoming fv).1
  by_cases q : f = i
  · exact ⟨j,q ▸ n,(e j).mpr (.inr rfl)⟩
  exact ⟨i,q,(e i).mpr (.inl rfl)⟩

theorem across_eq {f g : F} {v i : V} (n : f ≠ g) (vi : a v i)
    (fv : u f v) (fi : u f i) (gv : u g v) (gi : u g i) (back : ¬D.forward f v i) :
    rotate fs u b v f = g := by
  have eq := c.only_in fv fi vi back
  obtain ⟨k,m,r⟩ := across c fs h fv
  exact ((two_exhaust (h.closed v i vi) ⟨fv,fi⟩ ⟨gv,gi⟩ n ⟨m,eq.symm ▸ r⟩).resolve_left k.symm)

theorem across_port {f : F} {v : V} (fv : u f v) :
    (b f v).2 = (b (rotate fs u b v f) v).1 := by
  obtain ⟨n,gv,gi⟩ := across c fs h fv
  obtain ⟨vi,fi,r⟩ := c.incoming fv
  exact c.only_out gv gi vi (of_not_not fun k => r ((D.opposite n vi fv fi gv gi).mpr k))

theorem one_predecessor (v : V) : Function.Injective (rotate fs u b v) := by
  intro f g eq
  by_cases fv : u f v
  · obtain ⟨n,j,w⟩ := across c fs h fv
    by_cases gv : u g v
    · obtain ⟨m,l,q⟩ := across c fs h gv
      have e : (b f v).2 = (b g v).2 := by
        rw [across_port c fs h fv,across_port c fs h gv,eq]
      obtain ⟨vi,fi,_⟩ := c.incoming fv
      have gi : u g (b f v).2 := e.symm ▸ (c.incoming gv).2.1
      have k := two_exhaust (h.closed v _ vi) ⟨fv,fi⟩ ⟨j,w⟩ n ⟨gv,gi⟩
      exact (k.resolve_right (fun t => m (t.trans eq))).symm
    rw [eq,rotate,ite_eq_right gv] at j
    contradiction
  rw [rotate,ite_eq_right fv] at eq
  by_cases gv : u g v
  · exact (fv (eq.symm ▸ (across c fs h gv).2.1)).elim
  rwa [rotate,ite_eq_right gv] at eq

end VertexDecision.FrameRecover

import VertexDecision.SideScan
import VertexDecision.OrientedSphere
import VertexDecision.OpenRename
import VertexDecision.Variants

namespace VertexDecision.FrameRecover
open Flare Relation

variable {F V : Type}

abbrev Dart (F V : Type) := F × V × V

def Good (u : F → V → Prop) (a : V → V → Prop) (d : Dart F V) :=
  a d.2.1 d.2.2 ∧ u d.1 d.2.1 ∧ u d.1 d.2.2

def Switch (d e : Dart F V) :=
  (d.1 = e.1 ∧ d.2.1 = e.2.2 ∧ d.2.2 = e.2.1) ∨
  (d.1 = e.1 ∧ d.2.1 = e.2.1 ∧ d.2.2 ≠ e.2.2) ∨
  (d.1 ≠ e.1 ∧ d.2.1 = e.2.1 ∧ d.2.2 = e.2.2)

abbrev Mark (F V : Type) := Dart F V × Bool

def Step (u : F → V → Prop) (a : V → V → Prop) (x y : Mark F V) :=
  Good u a x.1 ∧ Good u a y.1 ∧ Switch x.1 y.1 ∧ y.2 = !x.2

variable {u : F → V → Prop} {a : V → V → Prop}

theorem opposite (D : Direction u a) {d e : Dart F V}
    (q : Good u a d) (r : Good u a e) (s : Switch d e) :
    D.forward d.1 d.2.1 d.2.2 ↔ ¬D.forward e.1 e.2.1 e.2.2 := by
  obtain ⟨f,i,j⟩ := d
  obtain ⟨g,k,l⟩ := e
  simp only [Good,Switch] at *
  rcases s with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,h⟩|⟨h,rfl,rfl⟩
  · exact D.reverse q.1 q.2.1 q.2.2
  · exact D.through h q.1 r.1 q.2.1 q.2.2 r.2.2
  · exact D.opposite h q.1 q.2.1 q.2.2 r.2.1 r.2.2

def Reach (u : F → V → Prop) (a : V → V → Prop) (r : Dart F V) (d : Dart F V) :=
  ∃ b, ReflTransGen (Step u a) (r,true) (d,b)

theorem Reach.step {r d e : Dart F V} (h : Reach u a r d)
    (q : Good u a d) (w : Good u a e) (s : Switch d e) : Reach u a r e := by
  obtain ⟨b,p⟩ := h
  exact ⟨!b,p.tail ⟨q,w,s,rfl⟩⟩

variable [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a)
include h

theorem all_darts {r : Dart F V} (hr : Good u a r) :
    ∀ f i j, a i j → u f i → u f j → Reach u a r (f,i,j) := by
  have face {f : F} {i j : V} (ij : a i j) (fi : u f i) (fj : u f j)
      (q : Reach u a r (f,i,j)) :
      ∀ w t, a w t → u f w → u f t → Reach u a r (f,w,t) := by
    have spread {w t : V} (e : a w t) (fw : u f w) (ft : u f t)
        (z : Reach u a r (f,w,t)) : ∀ y, a w y → u f y → Reach u a r (f,w,y) := by
      intro y wy fy
      by_cases b : t = y
      · exact b ▸ z
      exact z.step ⟨e,fw,ft⟩ ⟨wy,fw,fy⟩ (.inr (.inl ⟨rfl,rfl,b⟩))
    have walk (w : V) (t : ReflTransGen (fun y z => a y z ∧ u f y ∧ u f z) i w) :
        ∀ y, a w y → u f y → Reach u a r (f,w,y) := by
      induction t with
      | refl => exact spread ij fi fj q
      | @tail b c _ e ih =>
        have bc := h.both _ _ e.1
        exact spread bc e.2.2 e.2.1 ((ih c e.1 e.2.2).step e ⟨bc,e.2.2,e.2.1⟩
          (.inl ⟨rfl,rfl,rfl⟩))
    exact fun w t wt fw ft => walk w (h.boundary f i w fi fw) t wt ft
  apply Direction.dual_induction h (f := r.1) (P := fun f =>
    ∀ i j, a i j → u f i → u f j → Reach u a r (f,i,j))
  · exact face hr.1 hr.2.1 hr.2.2 ⟨true,.refl⟩
  intro x y i j ij xi xj yi yj hx
  by_cases eq : x = y
  · exact eq ▸ hx
  exact face ij yi yj ((hx i j ij xi xj).step ⟨ij,xi,xj⟩ ⟨ij,yi,yj⟩
    (.inr (.inr ⟨eq,rfl,rfl⟩)))

theorem orient {r : Dart F V} (hr : Good u a r) :
    ∃ D : Direction u a, ∀ f i j, a i j → u f i → u f j →
      (ReflTransGen (Step u a) (r,true) ((f,i,j),true) ↔ D.forward f i j) := by
  obtain ⟨D,d⟩ := Direction.prescribe h (f:=r.1) (i:=r.2.1) (j:=r.2.2) True
  have parity (x : Mark F V) (t : ReflTransGen (Step u a) (r,true) x) :
      D.forward x.1.1 x.1.2.1 x.1.2.2 ↔ x.2 = true := by
    induction t with
    | refl => exact iff_of_true (d.mpr trivial) rfl
    | @tail x y _ e ih =>
      have m := opposite D e.1 e.2.1 e.2.2.1
      rw [e.2.2.2]
      cases k : x.2 <;> simp [k] at ih ⊢ <;> tauto
  refine ⟨D,fun f i j ij fi fj => ⟨fun t => (parity _ t).mpr rfl,fun m => ?_⟩⟩
  obtain ⟨b,t⟩ := all_darts h hr f i j ij fi fj
  have k : b = true := (parity _ t).mp m
  exact k ▸ t

end VertexDecision.FrameRecover

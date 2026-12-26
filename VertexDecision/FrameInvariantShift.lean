import VertexDecision.FrameInvariantMax

namespace VertexDecision.FrameInvariant
open Flare Variants FrameRecover ContactOptions

theorem shift_three {n t a b c : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (x : shift n t a < shift n t b) (y : shift n t b < shift n t c) :
    (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
  unfold shift at x y
  split_ifs at x y <;> omega

theorem shift_four {n t a b c d : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n)
    (x : shift n t a < shift n t b) (y : shift n t b < shift n t c)
    (z : shift n t c < shift n t d) :
    (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
    (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c) := by
  unfold shift at x y z
  split_ifs at x y z <;> omega

variable {F V : Type} {u : F → V → Prop} {a : V → V → Prop} {D : Direction u a}
    {d e : Frame F V} {m : V → ℕ} {z : F → V → V2} {j : V → F → F → Prop}
    (t : Maximal u d m)

include t

theorem cut_surface (b : V → ℕ) (s : OnSurface d j) (q : Groups u z j) :
    OnSurface (cut d m b) j := by
  intro v i k l r ik kl lr il kr
  obtain ⟨iv,lv,_⟩ := q.matchAt _ _ _ il
  obtain ⟨kv,rv,_⟩ := q.matchAt _ _ _ kr
  have li := q.symmetric _ _ _ il
  have rk := q.symmetric _ _ _ kr
  rcases shift_four (t.bound iv) (t.bound kv) (t.bound lv) (t.bound rv) ik kl lr with
    ⟨x,y,w⟩|⟨x,y,w⟩|⟨x,y,w⟩|⟨x,y,w⟩
  · exact s v i k l r x y w il kr
  · exact q.transitive _ _ _ _ il (q.symmetric _ _ _ (s v k l r i x y w kr li))
  · exact q.transitive _ _ _ _ il (q.transitive _ _ _ _ (s v l r i k x y w li rk) rk)
  exact q.transitive _ _ _ _ (q.symmetric _ _ _ (s v r i k l x y w rk il)) rk

theorem cut_fan (b : V → ℕ) (s : Fan d z j) (q : Groups u z j) :
    Fan (cut d m b) z j := by
  intro v i k l ik kl h r
  obtain ⟨iv,lv,_⟩ := q.matchAt _ _ _ r
  obtain ⟨_,kv,_⟩ := q.matchAt _ _ _ h
  have ki := q.symmetric _ _ _ h
  have li := q.symmetric _ _ _ r
  rcases shift_three (t.bound iv) (t.bound kv) (t.bound lv) ik kl with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact s v i k l x y h r
  · exact (s v k l i x y (q.transitive _ _ _ _ ki r) ki).next.next
  exact (s v l i k x y li (q.transitive _ _ _ _ li h)).next

theorem cut_accept (b : V → ℕ) (policy : Policy) (w : Accept policy d u z) :
    Accept policy (cut d m b) u z := by
  obtain ⟨⟨j,q,x,y,k,l⟩,r⟩ := w
  exact ⟨⟨j,q,x,fun p => cut_surface t b (y p) q,fun p => cut_fan t b (k p) q,l⟩,r⟩

omit t

variable [Fintype F] [Fintype V] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a) (fs : FrameRecover.Index F)
    (c : Faithful D d) {E : Direction u a} (g : Faithful E e)
include h fs c g

theorem shifted {r : Dart F V} (o : Good u a r)
    (dr : D.forward r.1 r.2.1 r.2.2) (er : E.forward r.1 r.2.1 r.2.2)
    (policy : Policy) (w : Unfolds policy d p u) : Unfolds policy e p u := by
  choose base used eq using g.order.first
  obtain ⟨m,t⟩ := maximal c
  let b := fun v => d.around v (base v)
  have x : Anchored u a r base (cut d m b) :=
    ⟨o,⟨D,cut_faithful h fs c t base used,dr⟩,fun v => ⟨used v,by simp [cut,b,shift]⟩⟩
  have y : Anchored u a r base e :=
    ⟨o,⟨E,g,er⟩,fun v => ⟨used v,eq v⟩⟩
  obtain ⟨z,j,w⟩ := w
  exact (consistent h x y fs policy).mp ⟨z,j,cut_accept t b policy w⟩

end VertexDecision.FrameInvariant

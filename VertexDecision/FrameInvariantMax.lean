import VertexDecision.FrameRecoverSemantic

namespace VertexDecision.FrameInvariant
open Flare Variants FrameRecover

variable {F V : Type} {u : F → V → Prop} {a : V → V → Prop} {D : Direction u a}
    {d : Frame F V} {m : V → ℕ}

structure Maximal (u : F → V → Prop) (d : Frame F V) (m : V → ℕ) : Prop where
  last : ∀ v, ∃ f, u f v ∧ d.around v f = m v
  bound : ∀ {v f}, u f v → d.around v f ≤ m v

theorem maximal [Fintype F] (c : Faithful D d) : ∃ m, Maximal u d m := by
  classical
  have hit (v : V) : ∃ f, u f v ∧ ∀ g, u g v → d.around v g ≤ d.around v f := by
    let star := Finset.univ.filter (fun f => u f v)
    obtain ⟨i,iv,_⟩ := c.order.first v
    obtain ⟨f,t,q⟩ := Finset.exists_max_image star (d.around v) ⟨i,by simp [star,iv]⟩
    exact ⟨f,(Finset.mem_filter.mp t).2,fun g gv => q _ (by simp [star,gv])⟩
  choose f inc k using hit
  exact ⟨fun v => d.around v (f v),fun v => ⟨f v,inc v,rfl⟩,fun {v g} gv => k v g gv⟩

variable [Fintype F] [Fintype V] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a) (fs : FrameRecover.Index F)
    (c : Faithful D d) (t : Maximal u d m)

include h fs c t

theorem consecutive {v : V} {f g : F} (ne : f ≠ g)
    (fv : u f v) (gv : u g v) (gi : u g (d.nextTo f v).2) :
    (d.around v g = 0 ∧ d.around v f = m v) ∨ d.around v g = d.around v f + 1 := by
  classical
  rcases c.order.advance ne fv gv gi with z|k
  · left
    obtain ⟨k,kv,top⟩ := t.last v
    obtain ⟨l,j,w⟩ := across c.ports fs h kv
    have eq := c.order.advance l kv j w
    have le := t.bound j
    have zero : d.around v (rotate fs u d.nextTo v k) = 0 := by omega
    have y := c.order.unique j gv (zero.trans z.symm)
    obtain ⟨vi,fi,b⟩ := c.ports.incoming fv
    have x := across_eq c.ports fs h ne vi fv fi gv gi b
    have fk := one_predecessor c.ports fs h v (x.trans y.symm)
    exact ⟨z,fk.symm ▸ top⟩
  exact .inr k

omit h fs c t in
def shift (n b i : ℕ) := if i < b then n+1-b+i else i-b

omit h fs c t in
theorem shift_inj {n b i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (e : shift n b i = shift n b j) : i = j := by
  unfold shift at e
  split_ifs at e <;> omega

omit h fs c t in
theorem shift_succ {n b i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hb : b ≤ n)
    (q : (j = 0 ∧ i = n) ∨ j = i+1) :
    shift n b j = 0 ∨ shift n b j = shift n b i + 1 := by
  unfold shift
  split_ifs <;> omega

omit h fs c t in
def cut (d : Frame F V) (m b : V → ℕ) : Frame F V :=
  {d with around := fun v f => shift (m v) (b v) (d.around v f)}

theorem cut_faithful (base : V → F) (used : ∀ v, u (base v) v) :
    Faithful D (cut d m (fun v => d.around v (base v))) := by
  refine ⟨c.ports,c.triple,⟨fun v => ⟨base v,used v,by simp [cut,shift]⟩,?_,?_⟩⟩
  · intro v f g fv gv eq
    exact c.order.unique fv gv (shift_inj (t.bound fv) (t.bound gv) eq)
  intro v f g k fv gv gi
  exact shift_succ (t.bound fv) (t.bound gv) (t.bound (used v)) (consecutive h fs c t k fv gv gi)

end VertexDecision.FrameInvariant

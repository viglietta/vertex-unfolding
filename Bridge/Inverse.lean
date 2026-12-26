import Bridge.Net
import Bridge.Rim
import Bridge.Census

namespace Bridge.Inverse
open SingleCut ConvexUnfolding.SectionI.H1Cert

variable {ι V : Type} {d : Problem ι} {m : Nat} (b : Body d V m)

structure Chart (s : Masks.Mask m) where
  flags : List Bool
  kept : Nat → Nat → Prop
  sym : Dual.Symm kept
  conn : Dual.Conn Bridge.Column.corner kept (Bridge.Column.build flags).faces
  forest : Dual.Forest Bridge.Column.corner kept (Bridge.Column.build flags).faces
  top : kept 2 3
  num : V → Nat
  inject : ∀ {v w}, num v = num w → v = w
  index : ∀ v, num v < (Bridge.Column.build flags).next
  skip : ∀ v, num v ≠ 2
  cover : ∀ i, i < (Bridge.Column.build flags).next → i ≠ 2 → ∃ v, num v = i
  left : num b.left = 0
  right : num b.right = 1
  align : ∀ v w, b.edges s v w ↔
    Root.Cut Bridge.Column.corner (Bridge.Column.build flags).faces kept (num v) (num w)

variable {b} {s : Masks.Mask m}

theorem Chart.paths (c : Chart b s) (v w : V) :
    Reach (b.edges s) v w ↔
    Reach (Root.Cut Bridge.Column.corner (Bridge.Column.build c.flags).faces c.kept)
      (c.num v) (c.num w) := by
  constructor
  · exact Reach.lift c.num (fun e => .single ((c.align _ _).mp e))
  · let edge := Root.Cut Bridge.Column.corner (Bridge.Column.build c.flags).faces c.kept
    have pull : ∀ i j, Reach edge i j → ∀ a z, c.num a = i → c.num z = j →
        Reach (b.edges s) a z := by
      intro i j path
      induction path with
      | refl i =>
        intro a z ea ez
        rw [c.inject (ea.trans ez.symm)]
        exact .refl _
      | @step i x j e _ ih =>
        intro a z ea ez
        have h : x < (Bridge.Column.build c.flags).next := by
          obtain ⟨f,_,hf,_,_,_,fx,_,_⟩ := e.1.2
          exact (Bridge.Column.built c.flags).1.invariant.1.1 _ _ hf fx
        have hx : x ≠ 2 := by
          intro eq
          subst x
          have eq3 := Bridge.Column.third_only c.flags (Dual.ie_symm e.1)
          exact e.2 (eq3.symm ▸ c.sym 2 3 c.top)
        obtain ⟨u, eu⟩ := c.cover x h hx
        exact .step ((c.align a u).mpr (by rw [ea,eu]; exact e)) (ih u z eu ez)
    exact fun path => pull _ _ path v w rfl rfl

theorem Chart.separated (c : Chart b s) : ¬ Reach (b.edges s) b.left b.right := by
  have h := c.paths b.left b.right
  rw [c.left,c.right] at h
  exact fun path => (Bridge.Column.rooted c.flags c.sym c.conn c.forest).sep (h.mp path)

theorem Chart.attached (c : Chart b s) (v : V) :
    b.side s v ∨ Reach (b.edges s) v b.right := by
  have l := c.paths v b.left
  have r := c.paths v b.right
  rw [c.left] at l
  rw [c.right] at r
  exact (Bridge.Column.two c.flags c.sym c.conn c.forest c.top (c.num v)
    (c.index v) (c.skip v)).imp l.mpr r.mpr

theorem Chart.conservation (c : Chart b s) :
    mass b.all b.w (b.side s) + mass b.all b.w (fun v => Reach (b.edges s) v b.right) =
      (b.all.map b.w).sum := by
  classical
  unfold mass
  induction b.all with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    have xor : ¬ (b.side s v ∧ Reach (b.edges s) v b.right) := by
      rintro ⟨l,r⟩
      exact c.separated ((Reach.reverse SingleCut.Forest.cutAdj_symm l).trans r)
    rcases c.attached v with l|r
    · have nr : ¬ Reach (b.edges s) v b.right := fun r => xor ⟨l,r⟩
      simp only [l,nr,ite_true,ite_false]
      omega
    · have nl : ¬ b.side s v := fun l => xor ⟨l,r⟩
      simp only [r,nl,ite_true,ite_false]
      omega

structure Evidence (b : Body d V m) (bits : Complexity.Word) (T h : Nat) : Prop where
  total : (b.all.map b.w).sum = 3*T
  cap : b.cap = T+h
  width : b.span = 2*h
  charts : ∀ a, Net Rat .weak bits a → Nonempty (Chart b a)
  left : ∀ a, Net Rat .weak bits a → mass b.all b.w (b.side a) ≤ T+h
  right : ∀ a, Net Rat .weak bits a →
    mass b.all b.w (fun v => Reach (b.edges a) v b.right) ≤ 2*T+h

theorem discharge {bits : Complexity.Word} {T h : Nat} (rule : Rule)
    (e : Evidence b bits T h) : ({ b with valid := valid rule bits } : Body d V m).G1 := by
  have chart : ∀ a, valid rule bits a = true → Nonempty (Chart b a) :=
    fun a v => e.charts a ((conditions Rat rule).1 v)
  constructor
  · intro a
    obtain ⟨c⟩ := chart _ a.property
    exact c.separated
  · intro a v
    obtain ⟨c⟩ := chart _ a.property
    exact c.attached v
  · intro a
    change mass b.all b.w (b.side a.val) ≤ b.cap
    rw [e.cap]
    exact e.left a.val ((conditions Rat rule).1 a.property)
  · intro a
    obtain ⟨c⟩ := chart _ a.property
    change b.cap ≤ mass b.all b.w (b.side a.val) + b.span
    rw [e.cap,e.width]
    have conservation := c.conservation
    rw [e.total] at conservation
    have right := e.right a.val ((conditions Rat rule).1 a.property)
    omega

end Bridge.Inverse

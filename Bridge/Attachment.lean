import Bridge.Obstruction
import Bridge.Inverse

namespace Bridge
open ConvexUnfolding MaskAdapter SingleCut

variable {m : Nat} {ι V : Type} {d : Problem ι} (b : Body d V m) {M : Mesh} (F : Frame M)

structure Numbering where
  num : V → Nat
  inject : ∀ {v w}, num v = num w → v = w
  index : ∀ v, num v < (Bridge.Column.build F.flags).next
  skip : ∀ v, num v ≠ 2
  cover : ∀ i, i < (Bridge.Column.build F.flags).next → i ≠ 2 → ∃ v, num v = i
  left : num b.left = 0
  right : num b.right = 1
  incidence : ∀ (e : Fin m) x y,
    (b.inside e ∧ Hinge.Pair (b.u e) (b.v e) x y) ↔
    (e.val ∈ F.patch.edges ∧ Hinge.Pair (F.index.left e.val) (F.index.right e.val) (num x) (num y))

namespace Numbering

variable {b F} (lab : Numbering b F)

private theorem complement (a : Masks.Mask m) (e : Fin m) :
    (hinges a).getD e.val false = false ↔ a e = true := by
  rw [List.getD_eq_getElem?_getD,hingeAt]
  simp

theorem align (size : m = M.edges.length) (a : Masks.Mask m) (x y : V) :
    b.edges a x y ↔ Root.Cut Bridge.Column.corner (Bridge.Column.build F.flags).faces
      (F.index.kept (hinges a)) (lab.num x) (lab.num y) := by
  rw [F.index.cut_iff]
  constructor
  · rintro ⟨e,he,bit,ends⟩
    obtain ⟨inPatch,sides⟩ := (lab.incidence e x y).mp ⟨he,ends⟩
    exact ⟨e.val,inPatch,(complement a e).mpr bit,sides⟩
  · rintro ⟨e,he,off,ends⟩
    have inRange : e < m := by rw [size]; exact F.label (F.patch_sub.subset he)
    let j : Fin m := ⟨e,inRange⟩
    obtain ⟨inside,sides⟩ := (lab.incidence j x y).mpr ⟨he,ends⟩
    exact ⟨j,inside,(complement a j).mp off,sides⟩

def chart {a : Masks.Mask m} (size : m = M.edges.length)
    (locked : F.Locked (hinges a)) (top : F.index.kept (hinges a) 2 3) :
    Inverse.Chart b a where
  flags := F.flags
  kept := F.index.kept (hinges a)
  sym := F.index.sym _
  conn := locked.conn
  forest := locked.forest
  top := top
  num := lab.num
  inject := lab.inject
  index := lab.index
  skip := lab.skip
  cover := lab.cover
  left := lab.left
  right := lab.right
  align := lab.align size a

end Numbering

structure RootTests (T h : Nat) : Prop where
  third : ∀ a : Masks.Mask m, RouteValid M (hinges a) (traversal M (hinges a)) →
    F.Locked (hinges a) → ¬ F.index.kept (hinges a) 2 3 → Overlaps M (hinges a)
  overload : ∀ a : Masks.Mask m, RouteValid M (hinges a) (traversal M (hinges a)) →
    F.Locked (hinges a) → F.index.kept (hinges a) 2 3 →
    (T+h < mass b.all b.w (b.side a) ∨
      2*T+h < mass b.all b.w (fun v => Reach (b.edges a) v b.right)) → Overlaps M (hinges a)

variable {b F} {bits : Complexity.Word} {T h : Nat}

theorem attach (lab : Numbering b F) (parsed : BinaryTarget.parseMesh bits = some M)
    (guards : Obstruction.Rejects F) (roots : RootTests b F T h)
    (a : Masks.Mask m) (net : Net Rat .weak bits a) :
    Nonempty (Inverse.Chart b a) ∧
    mass b.all b.w (b.side a) ≤ T+h ∧
    mass b.all b.w (fun v => Reach (b.edges a) v b.right) ≤ 2*T+h := by
  have locked := F.lock parsed net guards
  have ok : check M (hinges a) = true := by
    simpa [valid,BinaryTarget.accepts,parsed] using (net_iff Rat _ _ _).mpr net
  have route := ((check_correct (K := Rat) _ _).mp ok).2.1
  have top : F.index.kept (hinges a) 2 3 :=
    Classical.byContradiction (fun off => clear ok (roots.third a route locked off))
  have bound := fun over => clear ok (roots.overload a route locked top over)
  have size : m = M.edges.length := (hingeCount a).symm.trans route.1
  exact ⟨⟨lab.chart size locked top⟩,
    Nat.le_of_not_gt (fun high => bound (.inl high)),
    Nat.le_of_not_gt (fun high => bound (.inr high))⟩

theorem inverse_of_obstructions (lab : Numbering b F)
    (parsed : BinaryTarget.parseMesh bits = some M)
    (guards : Obstruction.Rejects F) (roots : RootTests b F T h)
    (total : (b.all.map b.w).sum = 3*T) (cap : b.cap = T+h) (width : b.span = 2*h) :
    Inverse.Evidence b bits T h :=
  ⟨total,cap,width,fun a n => (attach lab parsed guards roots a n).1,
    fun a n => (attach lab parsed guards roots a n).2.1,
    fun a n => (attach lab parsed guards roots a n).2.2⟩

end Bridge

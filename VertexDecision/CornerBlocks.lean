import VertexDecision.PolygonBlocks
import VertexDecision.PlateCycles

noncomputable section
namespace VertexDecision.Cap.Plates
open scoped Classical

variable {U K B R : Type} (A : Plates U K B R)

abbrev Token (R : Type) := R × Fin 6

def twin (x : R) := A.along.symm (A.hop x)

theorem next_twin (x : R) : A.along (A.twin x) = A.hop x :=
  A.along.apply_symm_apply _

theorem twin_next (x : R) : A.hop (A.twin x) = A.along x := by
  change A.swap (A.along (A.twin x)) = _
  rw [A.next_twin]
  exact A.involution _

theorem twin_twin (x : R) : A.twin (A.twin x) = x :=
  A.along.injective ((A.next_twin _).trans (A.twin_next _))

def loc : Token R → U ⊕ B
  | (x,0) | (x,4) => .inl (A.owner x)
  | (x,1) | (x,2) | (x,3) | (x,5) => .inr (A.point (A.along x))

def low : Token R → Belt R
  | (x,0) => (x,0)
  | (x,1) | (x,4) => (x,1)
  | (x,2) => (x,2)
  | (x,3) => (x,3)
  | (x,5) => (A.along x,0)

theorem kinds (i : Fin 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 :=
  (by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) i

def proceed : Token R ≃ Token R where
  toFun
    | (x,0) => (x,4)
    | (x,4) => (A.along x,0)
    | (x,1) => (x,2)
    | (x,2) => (x,3)
    | (x,3) => (A.twin x,5)
    | (x,5) => (x,1)
  invFun
    | (x,0) => (A.along.symm x,4)
    | (x,4) => (x,0)
    | (x,1) => (x,5)
    | (x,2) => (x,1)
    | (x,3) => (x,2)
    | (x,5) => (A.twin x,3)
  left_inv := by
    rintro ⟨x,i⟩
    rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
    · exact Prod.ext (A.twin_twin _) rfl
    · exact Prod.ext (A.along.symm_apply_apply _) rfl
  right_inv := by
    rintro ⟨x,i⟩
    rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
    · exact Prod.ext (A.along.apply_symm_apply _) rfl
    · exact Prod.ext (A.twin_twin _) rfl

theorem loc_same (z : Token R) : A.loc (A.proceed z) = A.loc z := by
  rcases z with ⟨x,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
  · exact congrArg Sum.inr ((congrArg A.point (A.next_twin _)).trans (A.hop_point _))
  · exact congrArg Sum.inl (A.stays _)

theorem unique_low (z w : Token R) (h : A.loc z = A.loc w) (e : A.low z = A.low w) : z = w := by
  rcases z with ⟨x,i⟩
  rcases w with ⟨y,j⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases kinds j with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [low,loc] at h e ⊢ <;> exact e

theorem proceed_long (z : Token R) : A.proceed (A.proceed z) ≠ z := by
  rcases z with ⟨x,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    intro e <;> try exact A.next_ne x (congrArg Prod.fst e)
  · exact (by decide : (3:Fin 6) ≠ 1) (congrArg Prod.snd e)
  · exact (by decide : (5:Fin 6) ≠ 2) (congrArg Prod.snd e)
  · exact (by decide : (1:Fin 6) ≠ 3) (congrArg Prod.snd e)
  · exact (by decide : (2:Fin 6) ≠ 5) (congrArg Prod.snd e)

def seam : Token R → Token R
  | (x,4) => (x,5)
  | (x,5) => (x,4)
  | w => w

def onBelt (w : Belt R) : Token R := (w.1,Fin.castLE (by decide) w.2)

theorem low_belt (w : Belt R) : A.low (onBelt w) = w := by
  rcases w with ⟨x,i⟩
  rcases phases i with rfl|rfl|rfl|rfl <;> rfl

theorem fixed (z : Token R) : seam z = z ↔ ∃ w : Option A.Label, onBelt (A.mark w) = z := by
  have yes (w : Belt R) : ∃ a, onBelt (A.mark a) = onBelt w :=
    ⟨A.mark.symm w,congrArg _ (A.mark.apply_symm_apply _)⟩
  constructor
  · rcases z with ⟨x,i⟩
    rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ => yes (x,0)
    · exact fun _ => yes (x,1)
    · exact fun _ => yes (x,2)
    · exact fun _ => yes (x,3)
    · intro h; cases h
    · intro h; cases h
  · rintro ⟨w,rfl⟩
    generalize A.mark w = v
    rcases v with ⟨z,i⟩
    rcases phases i with rfl|rfl|rfl|rfl <;> rfl

theorem next_belt (w : Belt R) : A.low (A.proceed (onBelt w)) = A.march w := by
  rcases w with ⟨x,i⟩
  rcases phases i with rfl|rfl|rfl|rfl <;> try rfl
  exact Prod.ext (A.next_twin x) rfl

variable (onto : Function.Surjective A.point)

include onto in
theorem covers (f : U ⊕ B) : ∃ z, A.loc z = f := by
  rcases f with u|b
  · obtain ⟨x,e⟩ := A.occupied u
    exact ⟨(x,0),congrArg _ e⟩
  · obtain ⟨x,rfl⟩ := onto b
    exact ⟨(A.along.symm x,1),congrArg Sum.inr (congrArg A.point (A.along.apply_symm_apply _))⟩

def probe (f : U ⊕ B) (n : ℕ) : Token R :=
  (A.hop^[n] A.root, f.elim (fun _ => 0) (fun _ => 1))

def primary (full : Function.Surjective A.point) (f : U ⊕ B) : Token R :=
  if h : ∃ n, A.loc (A.probe f n) = f then A.probe f (Nat.find h)
  else (A.covers full f).choose

theorem primary_loc (full : Function.Surjective A.point) (f : U ⊕ B) :
    A.loc (A.primary full f) = f := by
  unfold primary
  split
  · next h => exact Nat.find_spec h
  exact (A.covers full f).choose_spec

include onto in
theorem probe_hits [Fintype R] (f : U ⊕ B) : ∃ n, A.loc (A.probe f n) = f := by
  have h (x : R) : ∃ n : ℕ, A.hop^[n] A.root = x := by
    induction A.global A.root x with
    | refl => exact ⟨0,rfl⟩
    | tail _ e ih =>
      obtain ⟨n,rfl⟩ := ih
      exact ⟨n+1,by rw [Function.iterate_succ_apply'];exact e⟩
  rcases f with u|b
  · obtain ⟨x,t⟩ := A.occupied u
    obtain ⟨n,rfl⟩ := h x
    exact ⟨n,congrArg Sum.inl t⟩
  obtain ⟨x,rfl⟩ := onto b
  obtain ⟨n,q⟩ := h (A.along.symm x)
  exact ⟨n,congrArg Sum.inr (congrArg A.point ((congrArg A.along q).trans (A.along.apply_symm_apply _)))⟩

def subdivision (full : Function.Surjective A.point) :
    Blocks (Token R) (U ⊕ B) (Belt R) (Option A.Label) where
  block := A.loc
  start := A.low
  distinct := A.unique_low
  next := A.proceed
  same := A.loc_same
  long := A.proceed_long
  seed := A.primary full
  inside := A.primary_loc full
  seam := seam
  twice := by
    rintro ⟨x,i⟩
    rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  border := onBelt ∘ A.mark
  fixed := A.fixed
  pair := by
    rintro ⟨x,i⟩ h
    rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact (h rfl).elim

theorem block_cycle (z v : Token R) (e : A.loc z = A.loc v) : Cyclic A.proceed z v := by
  let P := Cyclic A.proceed z
  have step (i : Token R) (h : P i) : P (A.proceed i) := Relation.ReflTransGen.tail h rfl
  have plate (x y : R) (g : A.owner x = A.owner y) (p : P (x,0)) : P (y,0) := by
    have path := A.cycle _ _ g
    clear g
    induction path with
    | refl => exact p
    | @tail a b _ u ih => subst b; exact step _ (step _ ih)
  have corner (x y : R) (g : A.point (A.along x) = A.point (A.along y)) (p : P (x,1)) :
      P (y,1) := by
    by_cases eq : A.along x = A.along y
    · exact A.along.injective eq ▸ p
    have h : A.twin x = y := A.along.injective ((A.next_twin _).trans (A.flip eq g))
    rw [← h]
    exact step _ (step _ (step _ (step _ p)))
  have anchor (i : Token R) (p : P i) :
      (∃ a, A.loc i = Sum.inl (A.owner a) ∧ P (a,0)) ∨
      (∃ a, A.loc i = Sum.inr (A.point (A.along a)) ∧ P (a,1)) := by
    rcases i with ⟨x,k⟩
    have join : A.loc (x,1) = .inr (A.point (A.along (A.twin x))) :=
      congrArg Sum.inr ((A.hop_point _).symm.trans (congrArg A.point (A.next_twin x).symm))
    rcases kinds k with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨x,rfl,p⟩
    · exact .inr ⟨x,rfl,p⟩
    · exact .inr ⟨_,join,step _ (step _ (step _ p))⟩
    · exact .inr ⟨_,join,step _ (step _ p)⟩
    · exact .inl ⟨_,congrArg Sum.inl (A.stays x).symm,step _ p⟩
    · exact .inr ⟨x,rfl,step _ p⟩
  have up (x : R) (h : A.loc z = Sum.inl (A.owner x)) : P (x,0) := by
    rcases anchor z .refl with ⟨a,g,k⟩|⟨a,g,k⟩
    · exact plate a x (Sum.inl.inj (g.symm.trans h)) k
    · cases g.symm.trans h
  have atCorner (x : R) (h : A.loc z = Sum.inr (A.point (A.along x))) : P (x,1) := by
    rcases anchor z .refl with ⟨a,g,k⟩|⟨a,g,k⟩
    · cases g.symm.trans h
    · exact corner a x (Sum.inr.inj (g.symm.trans h)) k
  rcases v with ⟨x,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl
  · exact up x e
  · exact atCorner x e
  · exact step _ (atCorner x e)
  · exact step _ (step _ (atCorner x e))
  · exact step _ (up x e)
  · have eq : A.point (A.along x) = A.point (A.along (A.twin x)) :=
      (A.hop_point _).symm.trans (congrArg A.point (A.next_twin _).symm)
    have reach : P (A.twin (A.twin x),5) :=
      step _ (step _ (step _ (atCorner _ (e.trans (congrArg Sum.inr eq)))))
    rw [A.twin_twin] at reach
    exact reach

theorem base_identity :
    (A.subdivision onto).start ∘ (A.subdivision onto).border = A.mark := by
  funext w
  exact A.low_belt _

variable [Fintype R]

def layout : Outline (Belt R) (A.subdivision onto).Chip A.Label :=
  (A.subdivision onto).triangulate A.walk A.walk_cyclic
    (by rw [A.base_identity]; exact A.mark.injective)
    (fun w => (A.next_belt _).trans
      ((A.marked w).symm.trans (A.low_belt _).symm))

theorem layout_boundary : (A.layout onto).base ∘ (A.layout onto).wall = A.mark := by
  funext w
  exact ((A.subdivision onto).lifted _).1.trans (A.low_belt _)

theorem count [Fintype B] [Fintype U]
    (balance : Fintype.card B + Fintype.card U = Fintype.card R + 1) :
    Fintype.card (A.subdivision onto).Chip + 2 = Fintype.card (Option A.Label) := by
  have size := (A.subdivision onto).count
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at size
  rw [A.wall_count]
  omega

end VertexDecision.Cap.Plates

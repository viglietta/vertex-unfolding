import VertexDecision.Outline
import VertexDecision.Splice

noncomputable section
namespace VertexDecision.Cap
open scoped Classical

structure Blocks (Z F V W : Type) where
  block : Z → F
  start : Z → V
  distinct : ∀ x y, block x = block y → start x = start y → x = y
  next : Z ≃ Z
  same : ∀ z, block (next z) = block z
  long : ∀ z, next (next z) ≠ z
  seed : F → Z
  inside : ∀ i, block (seed i) = i
  seam : Z → Z
  twice : Function.Involutive seam
  border : W → Z
  fixed : ∀ z, seam z = z ↔ ∃ w, border w = z
  pair : ∀ z, seam z ≠ z → start (seam z) = start (next z)

namespace Blocks
variable {Z F V W : Type} (A : Blocks Z F V W)

def hub (z : Z) := A.seed (A.block z)

@[simp] theorem hub_block (z : Z) : A.block (A.hub z) = A.block z := A.inside _

@[simp] theorem hub_seed (f : F) : A.hub (A.seed f) = A.seed f := congrArg _ (A.inside f)

@[simp] theorem hub_next (z : Z) : A.hub (A.next z) = A.hub z := congrArg A.seed (A.same z)

theorem before (z : Z) : A.block (A.next.symm z) = A.block z := by
  rw [← A.same (A.next.symm z),Equiv.apply_symm_apply]

@[simp] theorem hub_before (z : Z) : A.hub (A.next.symm z) = A.hub z := congrArg A.seed (A.before z)

theorem no_loop (z : Z) : A.next z ≠ z := fun e => A.long z ((congrArg _ e).trans e)

def Live (z : Z) := z ≠ A.hub z ∧ A.next z ≠ A.hub z

abbrev Chip := {z // A.Live z}

theorem first_live (z : Z) (e : z = A.hub z) : A.Live (A.next z) := by
  unfold Live
  rw [A.hub_next,← e]
  exact ⟨A.no_loop z,A.long z⟩

theorem last_live (z : Z) (e : A.next z = A.hub z) : A.Live (A.next.symm z) := by
  unfold Live
  rw [A.hub_before,Equiv.apply_symm_apply,← e]
  exact ⟨fun h => A.long z ((congrArg A.next h.symm).trans (A.next.apply_symm_apply _)),
    (A.no_loop z).symm⟩

def point : Side A.Chip → V
  | (0,c) => A.start c.val
  | (1,c) => A.start (A.next c.val)
  | (2,c) => A.start (A.hub c.val)

theorem simple (c : A.Chip) : Function.Injective (fun i => A.point (i,c)) := by
  have n : A.start c.val ≠ A.start (A.next c.val) :=
    fun e => A.no_loop _ (A.distinct _ _ (A.same _) e.symm)
  have l : A.start c.val ≠ A.start (A.hub c.val) :=
    fun e => c.property.1 (A.distinct _ _ (A.hub_block _).symm e)
  have r : A.start (A.next c.val) ≠ A.start (A.hub c.val) :=
    fun e => c.property.2 (A.distinct _ _ ((A.same _).trans (A.hub_block _).symm) e)
  have three := (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2)
  intro i j h
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
    simp only [point] at h <;> grind

def lift (z : Z) : Side A.Chip :=
  if e : z = A.hub z then (2,⟨A.next z,A.first_live z e⟩)
  else if g : A.next z = A.hub z then (1,⟨A.next.symm z,A.last_live z g⟩)
  else (0,⟨z,e,g⟩)

theorem lifted (z : Z) :
    A.point (A.lift z) = A.start z ∧ A.point (turn (A.lift z)) = A.start (A.next z) := by
  unfold lift
  split
  · rename_i h
    exact ⟨congrArg _ ((A.hub_next z).trans h.symm),rfl⟩
  · split
    · rename_i h
      exact ⟨congrArg _ (A.next.apply_symm_apply z),
        congrArg _ ((A.hub_before z).trans h.symm)⟩
    · exact ⟨rfl,rfl⟩

theorem lift_middle (c : A.Chip) : A.lift c.val = (0,c) := by
  unfold lift
  rw [dite_eq_right c.property.1,dite_eq_right c.property.2]

theorem lift_right (c : A.Chip) (e : A.next (A.next c.val) = A.hub c.val) :
    A.lift (A.next c.val) = (1,c) := by
  unfold lift
  rw [dite_eq_right (show A.next c.val ≠ A.hub (A.next c.val) by simpa using c.property.2),
    dite_eq_left (show A.next (A.next c.val) = A.hub (A.next c.val) by simpa using e)]
  exact Prod.ext rfl (Subtype.ext (A.next.symm_apply_apply _))

theorem lift_left (c : A.Chip) (e : A.next.symm c.val = A.hub c.val) :
    A.lift (A.next.symm c.val) = (2,c) := by
  unfold lift
  rw [dite_eq_left (show A.next.symm c.val = A.hub (A.next.symm c.val) by simpa using e)]
  exact Prod.ext rfl (Subtype.ext (A.next.apply_symm_apply _))

def raw : Side A.Chip → Z
  | (0,c) => c.val
  | (1,c) => A.next c.val
  | (2,c) => A.next.symm c.val

theorem drop_lift (z : Z) : A.raw (A.lift z) = z := by
  unfold lift
  split
  · exact A.next.symm_apply_apply _
  · split
    · exact A.next.apply_symm_apply _
    · rfl

theorem lift_inj : Function.Injective A.lift :=
  Function.LeftInverse.injective A.drop_lift

def diagonal (x y : A.Chip) := A.next x.val = y.val

theorem classify (s : Side A.Chip) :
    (∃ z, A.lift z = s) ∨
    (∃ x y, A.diagonal x y ∧ (s = (1,x) ∨ s = (2,y))) := by
  rcases s with ⟨i,c⟩
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact .inl ⟨_,A.lift_middle c⟩
  · by_cases h : A.next (A.next c.val) = A.hub c.val
    · exact .inl ⟨_,A.lift_right c h⟩
    · refine .inr ⟨c,⟨A.next c.val,?_⟩,rfl,.inl rfl⟩
      simpa [Live] using And.intro c.property.2 h
  · by_cases h : A.next.symm c.val = A.hub c.val
    · exact .inl ⟨_,A.lift_left c h⟩
    · refine .inr ⟨⟨A.next.symm c.val,?_⟩,c,A.next.apply_symm_apply _,.inr rfl⟩
      simpa [Live] using And.intro h c.property.1

theorem fresh {x y : A.Chip} (e : A.diagonal x y) (z : Z) :
    A.lift z ≠ (1,x) ∧ A.lift z ≠ (2,y) := by
  constructor
  · intro h
    have w := (A.drop_lift z).symm.trans (congrArg A.raw h)
    have f : z = y.val := w.trans e
    rw [f,A.lift_middle] at h
    exact (by decide : (0:Fin 3) ≠ 1) (congrArg Prod.fst h)
  · intro h
    have w := (A.drop_lift z).symm.trans (congrArg A.raw h)
    have f : z = x.val := w.trans (A.next.symm_apply_eq.mpr e.symm)
    rw [f,A.lift_middle] at h
    exact (by decide : (0:Fin 3) ≠ 2) (congrArg Prod.fst h)

def oppose (s t : Side A.Chip) :=
  (∃ z, A.lift z = s ∧ A.lift (A.seam z) = t) ∨
  ∃ x y, A.diagonal x y ∧ ((s = (1,x) ∧ t = (2,y)) ∨ (s = (2,y) ∧ t = (1,x)))

theorem reverse {s t : Side A.Chip} (h : A.oppose s t) : A.oppose t s := by
  rcases h with ⟨z,rfl,rfl⟩|⟨x,y,d,h⟩
  · exact .inl ⟨_,rfl,congrArg _ (A.twice _)⟩
  · exact .inr ⟨x,y,d,h.elim (fun u => .inr u.symm) (fun u => .inl u.symm)⟩

theorem total (s : Side A.Chip) : ∃ t, A.oppose s t := by
  rcases A.classify s with ⟨z,rfl⟩|⟨x,y,h,rfl|rfl⟩
  · exact ⟨_,.inl ⟨z,rfl,rfl⟩⟩
  · exact ⟨_,.inr ⟨x,y,h,.inl ⟨rfl,rfl⟩⟩⟩
  · exact ⟨_,.inr ⟨x,y,h,.inr ⟨rfl,rfl⟩⟩⟩

theorem match_border {z : Z} {t : Side A.Chip} (h : A.oppose (A.lift z) t) :
    t = A.lift (A.seam z) := by
  rcases h with ⟨w,e,rfl⟩|⟨a,b,d,⟨e,_⟩|⟨e,_⟩⟩
  · rw [A.lift_inj e]
  · exact ((A.fresh d z).1 e).elim
  · exact ((A.fresh d z).2 e).elim

theorem single {s t u : Side A.Chip} (h : A.oppose s t) (g : A.oppose s u) : t = u := by
  rcases h with ⟨z,rfl,rfl⟩|⟨x,y,d,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact (A.match_border g).symm
  · rcases g with ⟨z,e,_⟩|⟨a,b,j,⟨e,rfl⟩|⟨e,_⟩⟩
    · exact ((A.fresh d z).1 e).elim
    · obtain rfl := (Prod.mk.inj e).2
      exact Prod.ext rfl (Subtype.ext (Eq.trans (Eq.symm d) j))
    · exact ((by decide : (1:Fin 3) ≠ 2) (congrArg Prod.fst e)).elim
  · rcases g with ⟨z,e,_⟩|⟨a,b,j,⟨e,_⟩|⟨e,rfl⟩⟩
    · exact ((A.fresh d z).2 e).elim
    · exact ((by decide : (2:Fin 3) ≠ 1) (congrArg Prod.fst e)).elim
    · obtain rfl := (Prod.mk.inj e).2
      exact Prod.ext rfl (Subtype.ext (A.next.injective (Eq.trans d (Eq.symm j))))

def mate (s : Side A.Chip) := (A.total s).choose

theorem valid (s : Side A.Chip) : A.oppose s (A.mate s) := (A.total s).choose_spec

theorem mate_twice : Function.Involutive A.mate :=
  fun s => A.single (A.valid _) (A.reverse (A.valid s))

theorem mate_fixed (s : Side A.Chip) :
    A.mate s = s ↔ ∃ w, A.lift (A.border w) = s := by
  constructor
  · intro h
    have a := A.valid s
    rw [h] at a
    rcases a with ⟨z,rfl,e⟩|⟨x,y,_,⟨rfl,e⟩|⟨rfl,e⟩⟩
    · obtain ⟨w,rfl⟩ := (A.fixed z).mp (A.lift_inj e)
      exact ⟨_,rfl⟩
    · exact ((by decide : (1:Fin 3) ≠ 2) (congrArg Prod.fst e)).elim
    · exact ((by decide : (2:Fin 3) ≠ 1) (congrArg Prod.fst e)).elim
  · rintro ⟨w,rfl⟩
    exact (A.match_border (A.valid _)).trans
      (congrArg A.lift ((A.fixed _).mpr ⟨w,rfl⟩))

theorem end_pair {s t : Side A.Chip} (h : A.oppose s t) (n : t ≠ s) :
    A.point t = A.point (turn s) := by
  rcases h with ⟨z,rfl,rfl⟩|⟨x,y,d,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rw [(A.lifted _).1,(A.lifted _).2,A.pair _ (fun e => n (congrArg _ e))]
  · exact congrArg A.start ((congrArg A.hub (Eq.symm d)).trans (A.hub_next _))
  · exact congrArg A.start d

variable {P : Type} (H : Blocks Z F V (Option P))

def triangulate (σ : Option P → Option P) (cyclic : ∀ x y, Cyclic σ x y)
    (injective : Function.Injective (H.start ∘ H.border))
    (follow : ∀ w, H.start (H.next (H.border w)) = H.start (H.border (σ w))) :
    Outline V H.Chip P where
  base := H.point
  corners := H.simple
  wall w := H.lift (H.border w)
  mate := H.mate
  reverse := H.mate_twice
  fixed := H.mate_fixed
  ends s := H.end_pair (H.valid s)
  succ := σ
  unique := by
    intro x y e
    exact injective (((H.lifted _).1.symm.trans e).trans (H.lifted _).1)
  follow w := ((H.lifted _).2.trans (follow _)).trans (H.lifted _).1.symm
  cycle := cyclic

def label : A.Chip ⊕ F ⊕ F → Z
  | .inl c => c.val
  | .inr (.inl i) => A.seed i
  | .inr (.inr i) => A.next.symm (A.seed i)

theorem label_bij : Function.Bijective A.label := by
  have initial (i : F) : A.hub (A.seed i) = A.seed i := A.hub_seed i
  have l (c : A.Chip) (i : F) : c.val ≠ A.seed i := fun e =>
    c.property.1 (by rw [e,initial])
  have r (c : A.Chip) (i : F) : c.val ≠ A.next.symm (A.seed i) := fun e =>
    c.property.2 (by rw [e,A.hub_before,initial,Equiv.apply_symm_apply])
  have n (i j : F) : A.seed i ≠ A.next.symm (A.seed j) := by
    intro e
    have t : i = j := by
      rw [← A.inside i,e,A.before,A.inside]
    subst j
    exact A.no_loop _ (A.next.eq_symm_apply.mp e)
  have inj : Function.Injective A.seed := Function.LeftInverse.injective A.inside
  constructor
  · rintro (a|a|a) (b|b|b) e <;> simp only [label,Sum.inl.injEq,Sum.inr.injEq] at e ⊢
    · exact Subtype.ext e
    · exact (l a b e).elim
    · exact (r a b e).elim
    · exact (l b a e.symm).elim
    · exact inj e
    · exact (n _ _ e).elim
    · exact (r b a e.symm).elim
    · exact (n _ _ e.symm).elim
    · exact inj (A.next.symm.injective e)
  · intro z
    by_cases p : z = A.hub z
    · exact ⟨.inr (.inl (A.block z)),p.symm⟩
    by_cases q : A.next z = A.hub z
    · exact ⟨.inr (.inr (A.block z)),(A.next.eq_symm_apply.mpr q).symm⟩
    · exact ⟨.inl ⟨z,p,q⟩,rfl⟩

theorem count [Fintype Z] [Fintype F] : Fintype.card A.Chip + 2 * Fintype.card F =
    Fintype.card Z := by
  have h := Fintype.card_congr (Equiv.ofBijective A.label A.label_bij)
  rw [Fintype.card_sum,Fintype.card_sum] at h
  omega

end Blocks
end VertexDecision.Cap

import VertexDecision.DiskSocket

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare DiskSection
open Flare.Sections (Form)
open scoped Classical

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool)
variable [Fintype P] [Fintype T]
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
variable (pos : CoreV V P B sel → V3)

def coreFace : CoreF U P sel → V3 → Prop :=
  FaceOn pos (L.coreUses special sel order C count)

def rimPos (d : UnitDisk P sel) (i : Fin 3) := pos (socket sel d i)

def install (b : Batch (UnitDisk P sel)) : SurfaceV V P B sel → V3
  | .inl (.inl x) => pos (.inl x)
  | .inl (.inr (d,k)) => b.pos d (.inr k)
  | .inr x => pos (.inr x)

omit [Fintype P] [Fintype T] in
theorem install_old (b : Batch (UnitDisk P sel)) (x : CoreV V P B sel) :
    install sel pos b (original sel x) = pos x := by cases x <;> rfl

structure CoreGeometry : Prop where
  distinct : Function.Injective pos
  covered : ∀ x, ∃ f, L.coreUses special sel order C count f x
  planar : ∀ f, Separation.FlatFace {x | L.coreFace special sel order C count pos f x}
  convex : ∀ f x y, L.coreEdge special sel order C count x y →
    L.coreUses special sel order C count f x → L.coreUses special sel order C count f y →
    ∃ l : Form, l.atPt (pos x) = 0 ∧ l.atPt (pos y) = 0 ∧
      ∀ z, L.coreUses special sel order C count f z → z ≠ x → z ≠ y → 0 < l.atPt (pos z)
  proper : let w := L.coreFace special sel order C count pos
    ∀ f g x, Hull (w f) x → Hull (w g) x → Hull (fun y => w f y ∧ w g y) x
  nonflat : let w := L.coreFace special sel order C count pos
    ∀ f g x y, f ≠ g → x ≠ y → w f x → w f y → w g x → w g y →
      Across (w f) (w g) ∨ Across (w g) (w f)

variable {L special sel order C count pos}

theorem CoreGeometry.frame (core : L.CoreGeometry special sel order C count pos) :
    Frames (L.coreFace special sel order C count pos) (rimPos sel pos) := by
  refine ⟨core.planar,?_⟩
  intro d i j ne
  obtain ⟨f,a,only⟩ := L.core_border special sel order C count d i j ne
  refine ⟨f,⟨⟨_,a.1,rfl⟩,⟨_,a.2,rfl⟩⟩,?_⟩
  rintro g ⟨⟨x,u,hx⟩,⟨y,v,hy⟩⟩
  exact only g ⟨(core.distinct hx) ▸ u,(core.distinct hy) ▸ v⟩

variable {M q : ℝ} {rank : UnitDisk P sel → ℝ} {b : Batch (UnitDisk P sel)}
variable (core : L.CoreGeometry special sel order C count pos)
variable (h : b.Valid M q (L.coreFace special sel order C count pos) (rimPos sel pos) rank)

include h

theorem install_local (d : UnitDisk P sel) (i : DiskMap.Pt) :
    install sel pos b (onDisk sel b.sort d i) = b.pos d i := by
  rcases i with i|i
  · exact (h.at_base d i).symm
  · rfl

theorem install_faces :
    L.shellFace special sel order b.sort C count (install sel pos b) =
      b.faces (L.coreFace special sel order C count pos) := by
  funext f x
  apply propext
  rcases f with f|⟨d,g⟩
  · constructor
    · rintro ⟨i,u,rfl⟩
      obtain ⟨j,v,rfl⟩ := (L.shell_original special sel order b.sort C count f i).mp u
      exact ⟨j,v,(install_old sel pos b j).symm⟩
    · rintro ⟨i,u,rfl⟩
      exact ⟨original sel i,(L.shell_old special sel order b.sort C count f i).mpr u,
        install_old sel pos b i⟩
  · rw [Batch.faces,h.at_panel]
    constructor
    · rintro ⟨i,u,rfl⟩
      obtain ⟨j,v,rfl⟩ := (L.shell_added special sel order b.sort C count d g i).mp u
      exact ⟨j,v,(install_local h d j).symm⟩
    · rintro ⟨i,u,rfl⟩
      exact ⟨onDisk sel b.sort d i,(L.shell_local special sel order b.sort C count d g i).mpr u,
        install_local h d i⟩

include core

theorem no_cross (x : CoreV V P B sel) (d : UnitDisk P sel) (k : Option Index) :
    pos x ≠ b.pos d (.inr k) := by
  intro e
  obtain ⟨f,u⟩ := core.covered x
  obtain ⟨_,v⟩ := h.core_only f d (.inr k) ⟨x,u,e⟩
  contradiction

theorem install_inj : Function.Injective (install sel pos b) := by
  rintro ((x|⟨d,i⟩)|x) ((y|⟨e,j⟩)|y) eq
  · exact congrArg Sum.inl (congrArg Sum.inl (Sum.inl.inj (core.distinct (a₁ := .inl x) (a₂ := .inl y) eq)))
  · exact (no_cross core h (.inl x) e j eq).elim
  · exact (show (Sum.inl x : CoreV V P B sel) ≠ Sum.inr y by simp) (core.distinct eq) |>.elim
  · exact (no_cross core h (.inl y) d i eq.symm).elim
  · change b.pos d (.inr i) = b.pos e (.inr j) at eq
    have de := h.equal_disk eq
    subst e
    have ij := Sum.inr.inj ((h.geometry d).distinct eq)
    rw [ij]
  · exact (no_cross core h (.inr y) d i eq.symm).elim
  · exact (show (Sum.inr x : CoreV V P B sel) ≠ Sum.inl y by simp) (core.distinct eq) |>.elim
  · exact (no_cross core h (.inr x) e j eq).elim
  · exact congrArg Sum.inr (Sum.inr.inj (core.distinct (a₁ := .inr x) (a₂ := .inr y) eq))

theorem install_convex (f : IndexF U P sel) (x y : SurfaceV V P B sel)
    (e : L.shellEdge special sel order b.sort C count x y)
    (a : L.shellUses special sel order b.sort C count f x)
    (v : L.shellUses special sel order b.sort C count f y) :
    ∃ l : Form, l.atPt (install sel pos b x) = 0 ∧ l.atPt (install sel pos b y) = 0 ∧
      ∀ z, L.shellUses special sel order b.sort C count f z → z ≠ x → z ≠ y →
        0 < l.atPt (install sel pos b z) := by
  rcases f with f|⟨d,g⟩
  · obtain ⟨i,u,rfl⟩ := (L.shell_original special sel order b.sort C count f x).mp a
    obtain ⟨j,w,rfl⟩ := (L.shell_original special sel order b.sort C count f y).mp v
    obtain ⟨l,p,r,k⟩ := core.convex f i j (L.old_edges special sel order b.sort C count _ _ e) u w
    rw [install_old,install_old]
    refine ⟨l,p,r,?_⟩
    intro z hz n m
    obtain ⟨s,vs,rfl⟩ := (L.shell_original special sel order b.sort C count f z).mp hz
    rw [install_old]
    exact k s vs (fun a => n (a ▸ rfl)) (fun a => m (a ▸ rfl))
  · obtain ⟨i,u,rfl⟩ := (L.shell_added special sel order b.sort C count d g x).mp a
    obtain ⟨j,w,rfl⟩ := (L.shell_added special sel order b.sort C count d g y).mp v
    obtain ⟨l,p,r,k⟩ := (h.geometry d).convex g i j
      (L.disk_edges special sel order b.sort C count d i j e) u w
    rw [install_local h,install_local h]
    refine ⟨l,p,r,?_⟩
    intro z hz n m
    obtain ⟨s,vs,rfl⟩ := (L.shell_added special sel order b.sort C count d g z).mp hz
    rw [install_local h]
    exact k s vs (fun a => n (a ▸ rfl)) (fun a => m (a ▸ rfl))

omit core h

structure Installed (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (C : Walls.Base L.perm B U)
    (count : Fintype.card T + 2 = Fintype.card (Option P))
    (chart : Chart P sel) (p : SurfaceV V P B sel → V3) : Prop where
  distinct : Function.Injective p
  planar : ∀ f, Separation.FlatFace {x | L.shellFace special sel order chart C count p f x}
  convex : ∀ f x y, L.shellEdge special sel order chart C count x y →
    L.shellUses special sel order chart C count f x → L.shellUses special sel order chart C count f y →
    ∃ l : Form, l.atPt (p x) = 0 ∧ l.atPt (p y) = 0 ∧
      ∀ z, L.shellUses special sel order chart C count f z → z ≠ x → z ≠ y → 0 < l.atPt (p z)
  proper : let w := L.shellFace special sel order chart C count p
    ∀ f g x, Hull (w f) x ∧ Hull (w g) x ↔ Hull (fun y => w f y ∧ w g y) x
  nonflat : let w := L.shellFace special sel order chart C count p
    let uses := L.shellUses special sel order chart C count
    ∀ f g x y, f ≠ g → x ≠ y → uses f x → uses f y → uses g x → uses g y →
      Across (w f) (w g) ∨ Across (w g) (w f)

include h core in
theorem install_correct : L.Installed special sel order C count b.sort (install sel pos b) := by
  refine ⟨install_inj core h,?_,install_convex core h,?_,?_⟩
  · intro f
    rw [install_faces h]
    rcases f with f|⟨d,g⟩
    · exact core.planar _
    · exact (h.geometry d).planar g
  · rw [install_faces h]
    exact h.proper core.proper
  · intro w uses f g x y fg xy fx fy gx gy
    have a : w f (install sel pos b x) := ⟨x,fx,rfl⟩
    have v : w f (install sel pos b y) := ⟨y,fy,rfl⟩
    have c : w g (install sel pos b x) := ⟨x,gx,rfl⟩
    have d : w g (install sel pos b y) := ⟨y,gy,rfl⟩
    dsimp only [w] at a v c d ⊢
    rw [install_faces h] at a v c d ⊢
    exact h.nonflat core.nonflat f g _ _ fg ((install_inj core h).ne xy) a v c d

include core in
theorem CoreGeometry.extend
    (s : Spacing M q (L.coreFace special sel order C count pos) (rimPos sel pos) rank)
    (t : UnitDisk P sel → ℝ) (tp : ∀ d, 0 < t d) (height : UnitDisk P sel → ℝ) :
    ∃ b : Batch (UnitDisk P sel), b.Valid M q (L.coreFace special sel order C count pos)
        (rimPos sel pos) rank ∧ b.t = t ∧
      (∀ d, ∃ T, height d ≤ T ∧ Branches.Tall (b.chart d).O (b.W d) T) ∧
      L.Installed special sel order C count b.sort (install sel pos b) := by
  obtain ⟨b,h,e,tall⟩ := s.build core.frame t tp height
  exact ⟨b,h,e,tall,install_correct core h⟩

end VertexDecision.Cap.Outline

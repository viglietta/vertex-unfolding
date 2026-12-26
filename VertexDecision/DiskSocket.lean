import VertexDecision.DiskBatch
import VertexDecision.SurfaceRims

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare DiskMap
open scoped Classical

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)
variable [Fintype P] [Fintype T]
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))

abbrev CoreV (V P B : Type) (sel : Nonroot r → Fin 3) := Vertex V P sel ⊕ B
abbrev CoreF (U P : Type) (sel : Nonroot r → Fin 3) := Shell.Core U (SurfaceE P sel)

def original : CoreV V P B sel → SurfaceV V P B sel
  | .inl x => .inl (.inl x)
  | .inr x => .inr x

omit [Fintype P] [Fintype T] in
theorem original_inj : Function.Injective (original (V := V) (B := B) (P := P) sel) := by
  rintro (x|x) (y|y) e <;> simp_all [original]

def socket (d : UnitDisk P sel) (i : Fin 3) : CoreV V P B sel := .inl (.inr (i,d))

def onDisk (d : UnitDisk P sel) (i : Pt) : SurfaceV V P B sel :=
  .inl (Glue.place (mount sel chart) d i)

def standard : Chart P sel := fun _ => Equiv.refl _

def coreUses (f : CoreF U P sel) (x : CoreV V P B sel) :=
  L.shellUses special sel order (standard sel) C count (.inl f) (original sel x)

def coreEdge (x y : CoreV V P B sel) :=
  L.shellEdge special sel order (standard sel) C count (original sel x) (original sel y)

omit [Fintype P] [Fintype T] in
theorem old_index (f : CoreF U P sel) (d : UnitDisk P sel) (g : Panel) :
    (shellEquiv special sel).symm (Sum.inl f) ≠ Sum.inl (Sum.inr (d,g)) := by
  intro e
  have t := congrArg (shellEquiv special sel) e
  rw [Equiv.apply_symm_apply] at t
  contradiction

theorem shell_old (f : CoreF U P sel) (x : CoreV V P B sel) :
    L.shellUses special sel order chart C count (.inl f) (original sel x) ↔
      L.coreUses special sel order C count f x := by
  unfold coreUses shellUses
  generalize e : (shellEquiv special sel).symm (Sum.inl f) = w
  rcases w with (j|⟨d,p⟩)|u|v
  · cases x <;> rfl
  · exact (old_index special sel f d p e).elim
  · cases x <;> rfl
  · cases x <;> rfl

theorem shell_original (f : CoreF U P sel) (x : SurfaceV V P B sel) :
    L.shellUses special sel order chart C count (.inl f) x ↔
      ∃ y, L.coreUses special sel order C count f y ∧ original sel y = x := by
  refine ⟨?_,?_⟩
  · intro a
    rcases x with (x|⟨d,j⟩)|x
    · exact ⟨.inl x,(L.shell_old special sel order chart C count f _).mp a,rfl⟩
    · unfold shellUses at a
      generalize e : (shellEquiv special sel).symm (Sum.inl f) = w at a
      rcases w with (p|⟨e',g⟩)|u|v
      · exact False.elim a
      · exact (old_index special sel f e' g e).elim
      · exact False.elim a
      · rcases a with e|e|⟨_,_,_,_,_,e⟩ <;> contradiction
    · exact ⟨.inr x,(L.shell_old special sel order chart C count f _).mp a,rfl⟩
  · rintro ⟨x,p,rfl⟩
    exact (L.shell_old special sel order chart C count f x).mpr p

theorem shell_added (d : UnitDisk P sel) (g : Panel) (x : SurfaceV V P B sel) :
    L.shellUses special sel order chart C count (.inr (d,g)) x ↔
      ∃ i, has g i ∧ onDisk sel chart d i = x := by
  rcases x with x|x
  · change (∃ i, has g i ∧ Glue.place (mount sel chart) d i = x) ↔ _
    simp only [onDisk,Sum.inl.injEq]
  · exact ⟨fun e => False.elim e,fun ⟨_,_,e⟩ => by contradiction⟩

theorem shell_local (d : UnitDisk P sel) (g : Panel) (i : Pt) :
    L.shellUses special sel order chart C count (.inr (d,g)) (onDisk sel chart d i) ↔
      has g i :=
  Glue.placed_same _ (L.holds special sel order) (mount_disjoint sel chart) d _ _

theorem disk_edges (d : UnitDisk P sel) (x y : Pt)
    (e : L.shellEdge special sel order chart C count
      (onDisk sel chart d x) (onDisk sel chart d y)) :
    DiskMap.edge x y := by
  have ne : x ≠ y := by
    intro a
    subst y
    exact Walls.simple (L.deck special sel order chart count C) C _ e
  rcases e with ⟨u,v,_,e,f⟩|⟨j,u,v,g,e,f⟩
  · cases x <;> cases y <;> try contradiction
    exact .inl (.boundary _ _ (fun a => ne (congrArg Sum.inl a)))
  · obtain ⟨rfl,rfl⟩ := Glue.disjoint_places _ (mount_disjoint sel chart) e
    obtain ⟨_,rfl⟩ := Glue.disjoint_places _ (mount_disjoint sel chart) f
    exact g

theorem old_edges (x y : CoreV V P B sel)
    (e : L.shellEdge special sel order chart C count (original sel x) (original sel y)) :
    L.coreEdge special sel order C count x y := by
  rcases x with x|x <;> rcases y with y|y
  · rcases e with p|⟨d,u,v,g,e,f⟩
    · exact .inl p
    cases u with
    | inr _ => contradiction
    | inl i =>
      cases v with
      | inr _ => contradiction
      | inl j =>
        have n : i ≠ j := by
          intro eq
          subst j
          rcases g with h|h <;> cases h <;> contradiction
        exact .inr ⟨d,DiskMap.base (chart d i),DiskMap.base (chart d j),.inl (.boundary _ _
          ((chart d).injective.ne n)),e,f⟩
  · exact e
  · exact e
  · exact e

theorem shell_closed (x y : SurfaceV V P B sel)
    (e : L.shellEdge special sel order chart C count x y) :
    ExactlyTwo (fun f => L.shellUses special sel order chart C count f x ∧
      L.shellUses special sel order chart C count f y) := by
  let S := shellEquiv (U := U) special sel
  obtain ⟨i,j,ne,all⟩ := Walls.closed (L.deck special sel order chart count C) C x y e
  refine ⟨S i,S j,S.injective.ne ne,fun f => ?_⟩
  simpa only [S,shellUses,Equiv.symm_apply_eq] using all (S.symm f)

theorem core_border (d : UnitDisk P sel) (i j : Fin 3) (ne : i ≠ j) :
    ∃! f, L.coreUses special sel order C count f (socket sel d i) ∧
      L.coreUses special sel order C count f (socket sel d j) := by
  let X := onDisk (V := V) (B := B) sel (standard sel) d (DiskMap.base i)
  let Y := onDisk (V := V) (B := B) sel (standard sel) d (DiskMap.base j)
  have ed : L.shellEdge special sel order (standard sel) C count X Y :=
    .inr ⟨d,_,_,.inl (.boundary i j ne),rfl,rfl⟩
  let p (f : IndexF U P sel) := L.shellUses special sel order (standard sel) C count f X ∧
    L.shellUses special sel order (standard sel) C count f Y
  obtain ⟨k,both,only⟩ := rim_count ne
  have h : p (.inr (d,k)) := (Glue.placed_both _ (L.holds special sel order)
    (mount_disjoint sel (standard sel)) d _ _ k).mpr both
  have unique {d' f} (a : p (.inr (d',f))) : d' = d ∧ f = k := by
    have u := Glue.from_disk _ (L.holds special sel order)
      (mount_disjoint sel (standard sel)) (d := d) (u := DiskMap.base i) (v := DiskMap.base j) (e := d') (f := f) a
    exact ⟨u.1,only _ u.2⟩
  obtain ⟨f,g,fg,u⟩ := L.shell_closed special sel order (standard sel) C count X Y ed
  have extra : ∃ z, p z ∧ z ≠ .inr (d,k) := by
    rcases (u _).mp h with a|a
    · exact ⟨g,(u g).mpr (.inr rfl),a.symm ▸ Ne.symm fg⟩
    · exact ⟨f,(u f).mpr (.inl rfl),a.symm ▸ fg⟩
  obtain ⟨z,hz,other⟩ := extra
  rcases z with z|⟨d',f'⟩
  · refine ⟨z,hz,?_⟩
    intro x hx
    have ec := Topology.two_exhaust (p := p) ⟨f,g,fg,u⟩ hz h other (z := .inl x) hx
    exact Sum.inl.inj (ec.resolve_right (by simp))
  · exact (other (congrArg Sum.inr (Prod.ext (unique hz).1 (unique hz).2))).elim

end VertexDecision.Cap.Outline

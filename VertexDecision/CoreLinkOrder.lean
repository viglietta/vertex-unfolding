import VertexDecision.LinkGuard
import VertexDecision.DiskRestriction

noncomputable section
namespace VertexDecision.LinkGuard
open Flare Cap Cap.Outline Shell DiskSection DiskMap
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 200000
set_option Elab.async false

variable {U E D : Type}

def Lateral (d : D) (a b : All U E D Panel) : Prop :=
  ∃ i, a = .inr (d,side i) ∨ b = .inr (d,side i)

variable {V T P B K R : Type} {r : T} {sel : Nonroot r → Fin 3}
variable {A : IndexF U P sel → V3 → Prop}

def RimOnly (pos : CoreV V P B sel → V3) (d : Development A) : Prop :=
  ∀ x f, FourAt d (pos x) f →
    ∃ i j, x = socket sel i j ∧ Lateral i (f 0) (f 2) ∧ Lateral i (f 1) (f 3)

variable {d : Development A} {pos : CoreV V P B sel → V3}

theorem RimOnly.bottom (h : RimOnly pos d) (x : B) : NoFour d (outlineFloor pos x) := by
  intro f q
  obtain ⟨i,j,e,_⟩ := h (.inr x) f q
  contradiction

theorem RimOnly.roof (h : RimOnly pos d) (x : V) : NoFour d (pos (.inl (.inl x))) := by
  intro f q
  obtain ⟨i,j,e,_⟩ := h (.inl (.inl x)) f q
  cases Sum.inl.inj e

theorem RimOnly.core (h : RimOnly pos d) (x : CoreV V P B sel) (f : Fin 4 ↪ IndexF U P sel)
    (a b : CoreF U P sel) (first : f 0 = .inl a) (other : f 2 = .inl b) :
    ¬ FourAt d (pos x) f := by
  intro q
  obtain ⟨i,j,_,⟨k,e|e⟩,_⟩ := h x f q
  · rw [first] at e
    contradiction
  · rw [other] at e
    contradiction

variable {L : Outline V T P} {s : P} {order : Ordinary P sel → Bool}
variable [Fintype P] [Fintype T] [Fintype U]
variable {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
variable {M q δ : ℝ} {rank : UnitDisk P sel → ℝ} {b : Batch (UnitDisk P sel)}
variable (core : L.CoreGeometry s sel order C count pos)
local notation "Core" => L.coreFace s sel order C count pos
local notation "Actual" => L.shellFace s sel order b.sort C count (install sel pos b)

omit [Fintype P] [Fintype T] [Fintype U] in
theorem near_disk {w : CoreF U P sel → V3 → Prop}
    (h : b.Valid M q w (rimPos sel pos) rank)
    (inj : Function.Injective pos) {u : CoreF U P sel} {x : CoreV V P B sel}
    (mm : w u (pos x)) {i : UnitDisk P sel}
    {v u'} (g : Meets (b.faces w) (pos x) i v u') :
    (∃ j, x = socket sel i j) ∧ Lateral i v u' := by
  obtain ⟨⟨n,k⟩,e,j⟩ := g
  change b.panel i (n,k) (pos x) at e
  obtain ⟨l,y,top⟩ := h.contact mm e
  have n₀ : n = false := y.1
  subst n
  exact ⟨⟨b.sort i l,inj top.symm⟩,k,j⟩

theorem locate_pairs {w : CoreF U P sel → V3 → Prop}
    (h : b.Valid M q w (rimPos sel pos) rank)
    (inj : Function.Injective pos) (cover : ∀ x, ∃ u, w u (pos x))
    {G : Links (UnitDisk P sel) (SurfaceE P sel)} {s' : SurfaceE P sel} {a : U}
    (e : Rims (b.faces w) G s' a) (frame : Frames w (rimPos sel pos))
    (clear : Clear M δ w (rimPos sel pos) s')
    (far : ∀ i, 2*M*Shell.range U (SurfaceE P sel) δ ≤ b.t i)
    {J : Links U K} {v : K → V3} (m : Contacts (b.faces w) J v) (ids : Function.Injective v) :
    ∀ dev : Development (b.faces w), dev.connected → RimOnly pos dev := by
  have z := clear.shield (b := b) e h frame far
  intro dev connected x f pair
  obtain ⟨i,c,t⟩ := disk_pairs (cap 0) e z m ids dev connected pair
  obtain ⟨u,hx⟩ := cover x
  obtain ⟨⟨j,ej⟩,g⟩ := near_disk h inj hx c
  exact ⟨i,j,ej,g,(near_disk h inj hx t).2⟩

omit [Fintype P] [Fintype T] [Fintype U] in
theorem joint_inj (plates : Plates U K B R) (inj : Function.Injective pos) :
    Function.Injective (fun k => outlineFloor pos (plates.point (plates.left k))) := by
  intro i j e
  apply plates.distinct
  exact Sum.inr.inj (inj (a₁ := .inr (plates.point (plates.left i)))
    (a₂ := .inr (plates.point (plates.left j))) e)

omit [Fintype U] in
theorem covered (core : L.CoreGeometry s sel order C count pos) : ∀ x, ∃ u, Core u (pos x) := by
  intro x
  obtain ⟨u,y⟩ := core.covered x
  exact ⟨u,x,y,rfl⟩

omit [Fintype P] [Fintype T] [Fintype U] in
theorem transfer {A A' : IndexF U P sel → V3 → Prop} (e : A = A')
    (h : ∀ dev : Development A', dev.connected → RimOnly pos dev) :
    ∀ dev : Development A, dev.connected → RimOnly pos dev := e.symm ▸ h

omit [Fintype U] in
private theorem rims_together {E D : Type} {w : All U E D Panel → V3 → Prop}
    {G : Links D E} {e : E} {u : U} {a a' : Fintype E} {b b' : Fintype D}
    (h : @Rims U E D Panel a b w G e u) : @Rims U E D Panel a' b' w G e u := by
  rw [Subsingleton.elim a' a, Subsingleton.elim b' b]
  exact h

theorem on_original (core : L.CoreGeometry s sel order C count pos)
    (h : b.Valid M q Core (rimPos sel pos) rank)
    (G : Links T (Nonroot r)) (conn : G.Connected)
    (plates : Plates U K B R) (eq : C.plate = plates.uses)
    (root : U) (anchor : L.PrivateAnchor s C root)
    (clear : Clear M δ Core (rimPos sel pos) (along (second s)))
    (far : ∀ i, 2*M*Shell.range U (SurfaceE P sel) δ ≤ b.t i) :
    ∀ dev : Development Actual, dev.connected → RimOnly pos dev := by
  have a := L.mounts s sel order b.sort C count _ (install_inj core h) G conn root anchor
  rw [install_faces h] at a
  have m := core.contacts plates eq b
  have out := locate_pairs (b := b) (w := Core) (pos := pos)
    (G := L.structureGraph s G sel order) (s' := along (second s)) (a := root)
    (J := plates.graph) (v := fun k => outlineFloor pos (plates.point (plates.left k)))
    h core.distinct (covered core) (rims_together a) core.frame clear far m (joint_inj plates core.distinct)
  exact transfer (install_faces h) out

end VertexDecision.LinkGuard

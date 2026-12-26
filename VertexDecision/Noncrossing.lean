import VertexDecision.StitchPairs
import VertexDecision.KeptScale

noncomputable section
namespace VertexDecision.Rim
open Flare Relation
variable {V F : Type}

def Hinges (uses : F → V → Prop) (adj : V → V → Prop)
    (available : V → F → F → Prop) :=
  ∃ join : V → F → F → Prop,
    (∀ i f g, join i f g → available i f g) ∧
    (∀ i, NoncrossingAt uses adj i (join i)) ∧
    ∀ x y, ReflTransGen (fun f g => ∃ i, join i f g ∨ join i g f) x y

def Opens (pos : V → V3) (uses : F → V → Prop) (adj : V → V → Prop) :=
  Dilation.realizes pos uses (Hinges uses adj)

end VertexDecision.Rim

namespace VertexDecision.DiskSection.Stitches
open Flare Cap Cap.Links DiskMap Branches LinkGuard Relation Rim
open scoped Classical
set_option maxHeartbeats 400000

variable {U D E V : Type} {G : Links D E} {walls : Shell.Core U E → V3 → Prop}
  {s : E} {b : Batch D} {r : Seats G} {rim : D → Fin 3 → V3}
  {d : Development (initial walls s)} {v : Development (b.faces walls)}
  {M q : ℝ} {rank : D → ℝ}
  {pos : V → V3} {uses : Shell.All U E D Panel → V → Prop} {adj : V → V → Prop}
  [Fintype V] [Fintype (Shell.All U E D Panel)]
local notation "F" => Shell.All U E D Panel

variable (h : Sound b r rim d v M q rank)
  (sphere : PolyhedralSphere (b.faces walls) pos uses adj)

include sphere in
theorem incidence {f : F} {i : V} (x : b.faces walls f (pos i)) : uses f i := by
  rw [sphere.corners] at x
  obtain ⟨y,m,e⟩ := x
  exact sphere.distinct e ▸ m

include sphere h in
theorem Sound.clean (iso : Isolated v)
    (safe : ∀ z k i, rim z k = pos i → NoncrossingAt uses adj i (r.pair s b z k)) (i : V) :
    NoncrossingAt uses adj i (Chosen b r rim d (pos i)) := by
  intro f g a c j l fa fc ga gc
  obtain ⟨fp,gp,_⟩ := h.correct j.2
  obtain ⟨ap,cp,_⟩ := h.correct l.2
  by_cases e : Shared b walls (pos i) f g
  · obtain ⟨_,ne,w,z⟩ := e
    exact adjacent_bypass sphere ne.symm fp gp w z rfl fa fc ga gc
  by_cases u : Shared b walls (pos i) a c
  · obtain ⟨_,ne,w,z⟩ := u
    exact adjacent_deleted sphere ne.symm ap cp w z rfl fa.symm ga.symm fc.symm gc.symm
      (incidence sphere fp) (incidence sphere gp)
  obtain ⟨z,k,t,o,y⟩ := h.two iso j l e u fa fc ga gc
  exact safe z k i t.symm f g a c o y fa fc ga gc

include h sphere in
theorem Sound.span (tree : G.Connected) (conn : d.connected) (x y : F) :
    ReflTransGen (fun f g => ∃ i, Chosen b r rim d (pos i) f g ∨
      Chosen b r rim d (pos i) g f) x y := by
  have atPoint {p : V3} {f g : F} (a : Joint b r rim d p f g) (n : f ≠ g) :
      ∃ i, Chosen b r rim d (pos i) f g := by
    have u := (h.correct a).1
    rw [sphere.corners] at u
    obtain ⟨i,_,rfl⟩ := u
    exact ⟨i,n,a⟩
  induction connected (b:=b) (r:=r) (rim:=rim) tree conn x y with
  | refl => exact .refl
  | @tail f g _ e ih =>
    by_cases n : f = g
    · exact n ▸ ih
    obtain ⟨p,a|a⟩ := e
    · obtain ⟨i,w⟩ := atPoint a n
      exact ih.tail ⟨i,.inl w⟩
    obtain ⟨i,w⟩ := atPoint a (Ne.symm n)
    exact ih.tail ⟨i,.inr w⟩

omit [Fintype V] [Fintype (Shell.All U E D Panel)] in
theorem to_opens {shape : F → V3 → Prop} (eq : shape = FaceOn pos uses)
    (u : Development shape) (conn : u.connected)
    (law : Hinges uses adj (fun i f g =>
      uses f i ∧ uses g i ∧ u.place f (pos i) = u.place g (pos i))) : Opens pos uses adj := by
  subst shape
  exact ⟨u,conn,law⟩

include h sphere in
theorem Sound.opens (tree : G.Connected) (conn : d.connected) (iso : Isolated v)
    (safe : ∀ z k i, rim z k = pos i → NoncrossingAt uses adj i (r.pair s b z k)) :
    Opens pos uses adj := by
  refine to_opens sphere.corners v h.kept.connected
    ⟨fun i => Chosen b r rim d (pos i),?_,h.clean sphere iso safe,h.span sphere tree conn⟩
  intro i f g t
  obtain ⟨a,c,e⟩ := h.correct t.2
  exact ⟨incidence sphere a,incidence sphere c,e⟩

end VertexDecision.DiskSection.Stitches

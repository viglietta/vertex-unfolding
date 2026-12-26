import VertexDecision.OrdinaryPolicyArrange

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection
open scoped Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {V T U K R : Type} {r : T}
variable [Fintype R] [Fintype T] [Fintype K] [Fintype V] [Fintype U]
variable (A : Pins U K R)
variable (L : Outline V T A.plates.Label)
variable (agree : ∀ w, L.succ w = A.plates.walk w)
variable (sel : Nonroot r → Fin 3)
variable (order : Ordinary A.plates.Label sel → Bool)
variable (count : Fintype.card T + 2 = Fintype.card (Option A.plates.Label))
variable (pos : CoreV V A.plates.Label A.Bottom sel → V3)
variable (ends : Bool → A.plates.Label → Fin 3)
variable (which : Ordinary A.plates.Label sel → Row → Bool → Bool)
variable (G : Links T (Nonroot r))
variable (M q t δ : ℝ) (rank : UnitDisk A.plates.Label sel → ℝ)

local notation "sp" => A.plates.special
local notation "C" => A.plates.bands L agree
local notation "core" => L.coreFace sp sel order C count pos
local notation "cut" => splitEdge sp sel
local notation "pinAt" => L.pin sp sel order pos ends which
local notation "data" => L.Parameters sp sel order C count pos ends which G M q t δ rationals rank
local notation "Use" => L.shellUses sp sel order
local notation "Adj" => L.shellEdge sp sel order

private theorem transfer_sides {X : Type} {v w : Fintype X} {m : ℕ} {p : X → Prop}
    (h : @Flags.mass X v p ≤ m) : @Flags.mass X w p ≤ m := by
  rwa [Subsingleton.elim w v]

theorem integer_opens (low : Function.Surjective (L.base ∘ L.wall)) (p : data)
    (supported : A.Original sel pos → Starting cut core pinAt t M) (n : ℕ)
    (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n)
    {l : ℕ} (price : Prices l pos M q t rank) :
    ∃ (chart : Chart A.plates.Label sel) (x : SurfaceV V A.plates.Label A.Bottom sel → ETR.Point),
      let v := ETR.spatial ∘ x
      let f := L.shellFace sp sel order chart C count v
      PolyhedralSphere f v (Use chart C count) (Adj chart C count) ∧
      (A.Original sel pos ↔ ∃ d : Development f, d.connected) ∧
      (A.Original sel pos ↔ Rim.Opens v (Use chart C count) (Adj chart C count)) ∧
      (∀ f, Flags.mass (Use chart C count f) ≤ max n 8) ∧
      ETR.CoordBound x (Dilation.outputBits (SurfaceV V A.plates.Label A.Bottom sel)
        (diskBits l (Nat.card (UnitDisk A.plates.Label sel)))) := by
  obtain ⟨b,h,height,field,installed,forward⟩ := p.construct_sized_ordered price
  have world := A.sphere L agree sel order b.sort count low installed
  have inj := Branches.face_injective world
  rw [install_faces h] at inj
  obtain ⟨x,hx,bits⟩ := SmallRat3.input field
  let out := Dilation.integer x (Dilation.common x)
  let use := Use b.sort C count
  have tr (law) : Dilation.realizes (install sel pos b) use law ↔
      Dilation.realizes (ETR.spatial ∘ out) use law := by
    rw [← hx]
    exact Dilation.integer_law x use law
  have back {z : Development (FaceOn (ETR.spatial ∘ out) use)} (conn : z.connected) :
      A.Original sel pos := by
    obtain ⟨d,k,_⟩ := (tr (fun _ => True)).mpr ⟨z,conn,trivial⟩
    exact p.extract h height A.plates rfl _ (A.plates.anchor L agree) d k
  have witness : A.Witness L agree sel order count pos ends which G M q t rank b
      (ETR.spatial ∘ out) use :=
    ⟨h,height,world,rfl,tr,fun y ρ ranks => forward ρ ranks inj (supported y),
      fun _ ⟨_,k,_⟩ => back k⟩
  have yes := A.opens_witness L agree sel order count pos ends which G M q t δ rank p witness
  have sphere := world
  unfold shellFace at sphere
  rw [← hx] at sphere
  obtain ⟨valid,_⟩ := Dilation.normalize x (Shell.plate (A.plates.owner A.plates.root)) sphere
  refine ⟨b.sort,out,valid,⟨?_,fun ⟨_,conn⟩ => back conn⟩,yes,?_,Dilation.bit_bound x _ bits⟩
  · intro y
    obtain ⟨d,k,_⟩ := yes.mp y
    exact ⟨d,k⟩
  intro f
  exact transfer_sides (L.side_bound sp sel order b.sort C count n plates f)

end VertexDecision.Cap.Pins

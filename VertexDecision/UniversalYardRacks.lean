import VertexDecision.UniversalYardBasis

noncomputable section
namespace VertexDecision.Universal.Yard
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (unit rate Parts Address LeadsOf)
open Fabric.Wide (Profiles)
open Travel (Profile Broad)
open SocketBlock (Piece)
open Wire (Sheet route)
open TileTime (stations)
open Ten.End (Range)
open scoped Classical
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 6000
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {d δ : ℝ} {a : Brace.Job Q} {up b : Bool} {i j : Bar.Node} {x : XY}

theorem ordinary (h : 0 < u) (a : Brace.Job Q) (big : 40000 ≤ L)
    (sense : Sheet u h Q → Bool) (up : Bool) (t : Brace.Plain i) :
    Obtain a h (.rack up i) (a.regular h big sense up t) := by
  let M := a.mask sense up i
  have s := Regular.small (by exact_mod_cast big : (40000:ℝ) ≤ L)
  have q : ScalarQ (1/(10*(L:ℝ))) := .div .one ((numQ 10).mul ⟨L,rfl⟩)
  let P : Profile (Regular.rim (1/(10*(L:ℝ))) M) :=
    ⟨1,Regular.Space.budget M,fun x _ => (Regular.Space.reserve _ x).2,
      _,Regular.Space.prototype s q M 0⟩
  refine ⟨P,?_⟩
  let k := atCorner (Brace.shift u (a.hub u up) up i) (unit u)⁻¹
  change (6:ℝ)/25 ≤ 1 ∧ Regular.Space.budget M (k (a.pin u up i)) ≤ 6/25 ∧
    P.can (k (a.pin u up i)) ∧
    (∀ j, j ≠ .stem → Bar.parent j = i → Regular.Space.budget M (k (a.pin u up j)) ≤ 6/25) ∧
    (up = false → i = .arm true 17 → Regular.Space.budget M (k (a.pos u)) ≤ Beam.limit)
  have f : k (a.pin u up i) = Regular.contact (Brace.axis (Brace.head up i)) := Brace.front h _ _ _
  rw [f]
  refine ⟨by norm_num,?_,?_,?_,?_⟩
  · apply le_of_eq
    exact Regular.Space.pin_limit (j:= !sense (a.incoming h up i)) (by
      simp [M,Brace.Job.mask,Brace.mode])
  · refine ⟨_,Regular.Space.prototype s q M (Brace.axis (Brace.head up i)),fun x hx ne => ?_⟩
    exact Regular.Space.ahead s q _ _ hx ne
  · intro j ne w
    obtain rfl := Brace.following t ne w
    have r : k (a.pin u up (Brace.after i)) = Regular.contact (Brace.axis (Brace.foot up i)) :=
      Brace.back h _ _ t
    rw [r]
    exact (Regular.Space.pin_limit (M:=M) (i:=Brace.axis (Brace.foot up i))
      (j:=sense (a.tile h up (Brace.after i))) (by
        simp [M,Brace.Job.mask,Brace.mode,(Brace.verified up t).1.symm])).le
  intro _ x
  exact (Brace.Plain.minor t x).elim

theorem fork (h : 0 < u) (a : Brace.Job Q) (big : 40000 ≤ L) (up flip : Bool) :
    Obtain a h (.rack up .fork) (a.fork h big up flip) := by
  let T := Fabric.Tines.rack up flip
  have f := Prong.brace h a big up flip
  let P : Profile (a.fork h big up flip).rim :=
    ⟨3/4,Prong.budget T L,fun z _ => (Prong.own _ _ z).2,_,f.1⟩
  refine ⟨P,?_⟩
  refine ⟨by change (6:ℝ)/25 ≤ 3/4; norm_num,?_,⟨_,f.1,f.2⟩,?_,by nofun⟩
  · exact (Prong.brace_cost (r:=L) h a up flip none).le
  intro j ne p
  obtain ⟨b,rfl⟩ := Brace.child ne p
  exact (Prong.brace_cost (r:=L) h a up flip (some b)).le

end VertexDecision.Universal.Yard


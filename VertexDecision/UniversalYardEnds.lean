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

open Supply.Bank (input)

theorem beam (h : 0 < u) (a : Brace.Job Q) (large : 10^9 ≤ u)
    (r : Range d δ) : Obtain a h .stick (Beam.plate a h r false) := by
  let k : ℝ := if a.long then rate u ^ 4 else 0
  have q : ScalarQ k := by
    have l := rateQ u
    unfold k; split <;> scalar_closure
  obtain ⟨l,t⟩ := Lattice.tiny large
  have lo : 0 ≤ k := by unfold k; split <;> positivity
  have hi : k ≤ 1/10^30 := by
    unfold k; split
    · exact (pow_le_pow_left₀ l.le t 4).trans (by norm_num)
    norm_num
  have g := Beam.prototype q lo hi
  let p : Profile (Beam.body (input u a.long)) :=
    ⟨Beam.limit,fun _ => Beam.limit,fun _ _ => le_rfl,_,g⟩
  refine ⟨p,rfl,limit.2.2,limit.2.1,?_⟩
  have e : (a.mark u h).origin = 0 := rfl
  change p.can (atCorner 0 (unit u)⁻¹ (a.mark u h).origin)
  rw [e,show atCorner 0 (unit u)⁻¹ 0 = 0 by simp [atCorner,realPt]]
  exact lens_can p g (Beam.leads lo).1 Beam.exact_axis rational2.origin (Beam.rational q)

theorem cap (h : 0 < u) (a : Brace.Job Q) (large : 10^9 ≤ u)
    (r : Range (1/(L:ℝ)) (rate u^2)) :
    Obtain a h .cap (Beam.plate a h r true) := by
  let δ := rate u ^ 2
  have q := smallQ L
  have v := tinyQ u
  have t : rate u^2 ≤ 1/10^10 := (Beam.tiny large).trans (by norm_num)
  have own (x : V2) : Beam.Cap.budget x ≤ 7/50 := by
    unfold Beam.Cap.budget
    split
    · exact limit.2.1
    exact le_rfl
  have g := Beam.Cap.prototype q v r t
  let p : Profile (Beam.hat (1/(L:ℝ)) δ) :=
    ⟨7/50,Beam.Cap.budget,fun x _ => own x,_,g⟩
  refine ⟨p,le_rfl,?_,?_⟩
  · change Beam.Cap.budget (atCorner 0 (unit u)⁻¹ 0) ≤ Beam.limit
    simp [atCorner,realPt,Beam.Cap.budget]
  change p.can (atCorner 0 (unit u)⁻¹ 0)
  rw [show atCorner 0 (unit u)⁻¹ 0 = 0 by simp [atCorner,realPt]]
  exact lens_can p g (Beam.Cap.leads r) (Beam.Cap.fits r t).1 rational2.origin
    (Beam.Cap.rational q v)

theorem jaw_pos (a : Brace.Job Q) (h : 0 < u) (up b : Bool) :
    atCorner (Jaw.offset (Bar.scale (u^4)) (a.pos u) up) (unit u)⁻¹
      (a.pin u up (.arm b 17)) = Jaw.rear b := by
  have w : SocketBlock.post up (.arm b 17) = Bar.joint (.arm b 17) := by
    cases up <;> cases b <;> decide
  unfold Brace.Job.pin Brace.atPin Fabric.Tines.rackPoint Brace.Job.hub
  rw [w]
  exact Jaw.location (SocketBlock.scale_pos (show 0 < u^4 from pow_pos h _)) (a.pos u) up _

theorem jaw (h : 0 < u) (a : Brace.Job Q) (r : Range (1/(L:ℝ)) (rate u^2))
    (t : rate u^2 ≤ 1/10000000000) (up b : Bool) :
    Obtain a h (.rack up (.arm b 17)) (a.jawplate h r t up b) := by
  have d := smallQ L
  have v := tinyQ u
  have own (x : V2) : Sweep.jawLimit up b x ≤ 36/25 := by
    have f := limit.2.2
    unfold Sweep.jawLimit
    cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true,Sweep.endAt,Sweep.plain] <;>
      split_ifs <;> linarith only [f]
  have g := Sweep.prototype d v r t up b
  let p : Profile (Brace.jaw (1/(L:ℝ)) (rate u^2) up b) :=
    ⟨36/25,Sweep.jawLimit up b,fun x _ => own x,_,g⟩
  refine ⟨p,by change (6:ℝ)/25 ≤ 36/25; norm_num,?_,?_,?_,?_⟩
  · change Sweep.jawLimit up b (atCorner (Jaw.offset (Bar.scale (u^4)) (a.pos u) up)
      (unit u)⁻¹ (a.pin u up (.arm b 17))) ≤ 6/25
    rw [jaw_pos a h]
    cases up <;> simp [Sweep.jawLimit,Sweep.endAt,Sweep.plain]
    split
    · exact limit.2.2
    exact le_rfl
  · change p.can (atCorner (Jaw.offset (Bar.scale (u^4)) (a.pos u) up)
      (unit u)⁻¹ (a.pin u up (.arm b 17)))
    rw [jaw_pos a h]
    have z := Sweep.exact_jaw d v up b
    exact lens_can p g (Sweep.jaw r t up b).2 (Sweep.rational_axis b)
      (z _ (by rw [Brace.jaw_corners]; exact (Jaw.pins _ _ _ _).1)) z
  · exact fun j _ e => (no_child b j e).elim
  intro k _
  subst up
  change Sweep.jawLimit false b (atCorner (Jaw.offset (Bar.scale (u^4)) (a.pos u) false)
    (unit u)⁻¹ (a.pos u)) ≤ Beam.limit
  simp [Sweep.jawLimit,Sweep.endAt,atCorner,Jaw.offset,SocketBlock.center,Lattice.unit]

end VertexDecision.Universal.Yard


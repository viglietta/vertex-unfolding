import VertexDecision.UniversalRoomTip

noncomputable section
namespace VertexDecision.Universal.Room
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate unit Member LeadsOf Address StationPart blockAt)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End Ten.Contact
open Travel (Profile Broad)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {z : Slot} {i : Fin 8} {t : Build.Test} {b up : Bool}
    {xs : List V2} {d s δ w : ℝ} {j : Member} {x y p v : V2} {T : Pose}
    {r : Device.Raw u} {large : 10^9 ≤ u} {big : 40000 ≤ L}

open Lock (E)
open Lock.Plate (StrictSide)

theorem path_lens (s : ℝ) :
    Lock.Plate.path 0 (lengthVec s) = lens (linkAxis s) := by
  funext x
  ext <;> simp [Lock.Plate.path,Lock.Plate.footpath,Lock.place,Lock.perp,lengthVec,lens,linkAxis,
    dot2,Plane.det] <;> ring

theorem preimage {S : Set V2} (a : 0 < sq2 v)
    (e : StrictSide (lens v '' S) (lens v x) (lens v y)) : StrictSide S x y := by
  have inj : Function.Injective (lens v) := by
    intro x y g
    have q := Lens.distance v x y
    rw [g,sub_self,show sq2 0 = 0 by simp [sq2,dot2]] at q
    have p := (mul_eq_zero.mp q.symm).resolve_left a.ne'
    rw [← sub_eq_zero]
    ext <;> simp [sq2,dot2] at p ⊢ <;> nlinarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
  intro z hz
  rcases e _ (Set.mem_image_of_mem _ hz) with g|g|g
  · exact .inl (inj g)
  · exact .inr (.inl (inj g))
  right; right
  have id : Lock.det (lens v y-lens v x) (lens v z-lens v x) =
      sq2 v * Lock.det (y-x) (z-x) := by
    simp [Lock.det,lens,sq2,Plane.det,dot2]
    ring
  rw [id] at g
  exact pos_of_mul_pos_right g a.le

theorem link_fit (a : Tiny s) (t : ScalarQ s)
    (e : Lock.Plate.corners xs = lens (linkAxis s) '' Descriptor.link.cornerSet s) :
    Lens.Fits xs 1 (s^2/2) (fun _ => s^2/2) E ∧ Leads E 0 (Lock.Plate.corners xs) := by
  obtain ⟨l,f⟩ := (both_fits a t).1
  obtain ⟨_,m,r,⟨k,pos,w,ht⟩,b,j⟩ := f
  have u := m.symm ▸ r
  have g (x : V2) : dot2 E (lens (linkAxis s) x) = dot2 (linkAxis s) x := by simp [dot2,E,lens]
  have z : lens (linkAxis s) 0 = 0 := by ext <;> simp [lens,dot2,Plane.det]
  unfold Lens.Fits
  rw [e]
  refine ⟨⟨by unfold E; scalar_closure,by simp [sq2,dot2,E],zero_lt_one,⟨s^2/2,b,
    Lens.width w pos b (by rwa [m]),by simp⟩,b,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    rw [g,g]
    exact j _ hx _ hy (preimage u h)
  rintro _ ⟨x,hx,rfl⟩ q
  rw [g]
  simpa [dot2] using l _ hx (fun h => q (h ▸ z))

theorem link_profile (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (z : Slot) (j : Member) (e : j = .first ∨ j = .last) :
    let r := Device.hinge h large big z j
    ∃ P : Profile r.centered, P.width = rate u^2/2 ∧ (∀ x, P.limit x = rate u^2/2) ∧ P.can (seat r 0) := by
  intro r
  have z₀ : r.root = 0 := by rcases e with rfl|rfl <;> rfl
  have g : r.move = id := by
    funext x
    simp only [Device.Raw.move,Device.Raw.origin,z₀,(Lattice.At.zero u).read_eq h,neg_zero,zero_add,id_eq]
  have m : Lock.Plate.corners r.centered =
      lens (linkAxis (rate u)) '' Descriptor.link.cornerSet (rate u) := by
    rw [r.range,g,Set.image_id,← path_lens]
    change PhysicalHinge.marks _ _ _ _ = _
    rw [PhysicalHinge.actual]
    rcases e with rfl|rfl <;> rfl
  have rat : ScalarQ (rate u) := ⟨StationTime.rate u,StationTime.rate_eq u⟩
  obtain ⟨f,w⟩ := link_fit (Lattice.tiny large) rat m
  obtain ⟨Y,q,t⟩ := entry (hinge_data h large big z j) f r.zero w
  refine ⟨⟨rate u^2/2,(fun _ => rate u^2/2),fun _ _ => le_rfl,Y,q⟩,rfl,fun _ => rfl,?_⟩
  have p : seat r 0 = 0 := by rw [← z₀,seat,incoming]
  rw [p]
  exact ⟨_,q,t⟩

end VertexDecision.Universal.Room

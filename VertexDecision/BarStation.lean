import VertexDecision.Cradle

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

abbrev Bank := Bool ⊕ Seat

def bank (s : ℝ) (d : V2) (u : Bool) : Bank → Set V2
  | .inl f => jaw s d u f
  | .inr i => cradle s d u i

variable {s h t k x y : ℝ} {f g : V2 → V2} {d z : V2}

theorem bank_disjoint (pos : 0 < s) (sm : s ≤ 1/10000) (d : V2) (u : Bool) :
    Pairwise (fun i j => Apart (bank s d u i) (bank s d u j)) := by
  rintro (w|i) (v|j) ne
  · cases w <;> cases v
    · exact (ne rfl).elim
    · exact backward (jaws_apart pos sm d u)
    · exact jaws_apart pos sm d u
    · exact (ne rfl).elim
  · exact (jaw_room pos sm d u w).apart pos sm j
  · exact backward ((jaw_room pos sm d u v).apart pos sm i)
  · exact cradle_disjoint pos sm d u (fun e => ne (congrArg Sum.inr e))

theorem bank_height (pos : 0 < s) (sm : s ≤ 1/10000) (d : V2) (i : Bank) :
    low (bank s d false i) (d.2+3) ∧ high (bank s d true i) (d.2-3) := by
  cases i with
  | inl w => exact ⟨(jaw_height pos sm d false w).1.ext (by linarith),
    (jaw_height pos sm d true w).2.ext (by linarith)⟩
  | inr i => exact ⟨(cradle_height pos sm d i).1.ext (by linarith),
    (cradle_height pos sm d i).2.ext (by linarith)⟩

theorem bank_box (pos : 0 < s) (sm : s ≤ 1/10000) (d : V2) (u : Bool) (i : Bank)
    (pt : z ∈ bank s d u i) : |z.1-d.1| ≤ 7 ∧ |z.2-d.2| ≤ 9 := by
  cases i with
  | inl w =>
    exact ⟨((jaw_room pos sm d u w).1 z pt).trans (by norm_num),
      (jaw_limits pos sm pt).2.2.trans (by norm_num)⟩
  | inr i =>
    obtain ⟨a,b,c,e,_⟩ := cradle_range i
    have bound := cradle_box pos sm d u i z pt
    cases u <;> simp only [Slide.Near,seat,Prod.fst_sub,Prod.snd_sub,ite_true,
      Bool.false_eq_true,ite_false,abs_le] at bound ⊢ <;>
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

structure BarStation (s h t k x y : ℝ) (f g : V2 → V2) : Prop where
  long : Plank h k f
  cap : EndCap t (f E) g
  first : Pairwise (fun i j => Apart (bank s 0 false i) (bank s 0 false j))
  second : Pairwise (fun i j => Apart (bank s (hub x y) true i) (bank s (hub x y) true j))
  cross : ∀ i j, Apart (bank s 0 false i) (bank s (hub x y) true j)
  base : ∀ i, Apart (plank h f) (bank s 0 false i)
  endAt : ∀ i, Apart (plank h f) (bank s (hub x y) true i)
  below : ∀ i, Apart (bank s 0 false i) (endCap t g)
  above : ∀ i, Apart (endCap t g) (bank s (hub x y) true i)
  together : Apart (plank h f) (endCap t g)

theorem BarStation.probe (m : BarStation s h t k x y f g) : Probe s h t k x y f g := by
  refine ⟨m.long,m.cap,fun w => m.base (.inl w),fun w => m.endAt (.inl w),
    fun i => ?_,fun w => m.above (.inl w)⟩
  rw [rail_seats]
  exact m.base (.inr _)

theorem BarStation.read (m : BarStation s h t k x y f g) : Socket.Test x y k := m.probe.read

theorem place_station (pos : 0 < s) (sm : s ≤ 1/10000)
    (hp : 0 < h) (hs : h ≤ 1/10^16) (tp : 0 < t) (ts : t ≤ 1/100)
    (hx : |x| ≤ 1/10000000) (hy : |y| ≤ 1/10000) (len : x^2+(100+y)^2 = 10000+k^2) :
    BarStation s h t k x y (footpath (hub x y)) (hat (hub x y)) := by
  let d := hub x y
  have tall : 99 ≤ d.2 := by unfold d hub; linarith [(abs_le.mp hy).1]
  have short : d.2 ≤ 101 := by unfold d hub; linarith [(abs_le.mp hy).2]
  have mx : |d.1| ≤ 1/10000000 := hx
  have pr := place_probe pos sm hp hs tp ts hx hy len
  have keep (z : V2) (hz : z ∈ rectangle h d) := plank_limits hp hs mx tall short hz
  have base : RoomFor 0 false (rectangle h d) := by
    refine ⟨fun z hz => ?_,?_⟩
    · simpa using ((keep z hz).width short).trans (by norm_num : (1:ℝ)/100 ≤ 3)
    · exact fun z hz => (show (0:V2).2-7 ≤ 0 by norm_num).trans (keep z hz).height.1
  have tip : RoomFor d true (rectangle h d) := by
    refine ⟨fun z hz => ?_,?_⟩
    · linarith [(keep z hz).width short,abs_sub z.1 d.1]
    · exact fun z hz => (keep z hz).height.2.trans (by linarith)
  have level : high (triangleEnd t d) d.2 :=
    fun _ hz => sub_nonneg.mp (hat_limits tp ts hz).2.1
  have cap : RoomFor d true (triangleEnd t d) := by
    refine ⟨fun z hz => ?_,?_⟩
    · obtain ⟨a,_,b⟩ := hat_limits tp ts hz
      simp only [ratio,ite_true] at a
      linarith
    · exact fun z hz => by linarith [(hat_limits tp ts hz).2.2]
  have far : (0:V2).2+3 ≤ d.2-3 := by simp; linarith
  refine ⟨pr.long,pr.cap,bank_disjoint pos sm _ _,bank_disjoint pos sm _ _,
    fun i j => (bank_height pos sm 0 i).1.over ((bank_height pos sm d j).2.ext far),
    ?_,?_,fun i => (bank_height pos sm 0 i).1.over (level.ext (by linarith)),?_,
    low.over (fun z hz => (keep z hz).height.2) level⟩
  · rintro (w|i)
    · exact pr.foot w
    · exact base.apart pos sm i
  · rintro (w|i)
    · exact pr.top w
    · exact tip.apart pos sm i
  · rintro (w|i)
    · exact pr.free w
    · exact cap.apart pos sm i

theorem bar_station_iff (pos : 0 < s) (sm : s ≤ 1/10000)
    (hx : |x| ≤ 1/10000000) (hy : |y| ≤ 1/10000) (hk : |k| ≤ 1/1000) :
    (∃ f g, BarStation s ((delta s)^2) (delta s) k x y f g) ↔ x^2+(100+y)^2 = 10000+k^2 := by
  obtain ⟨hp,hs,tp,ts⟩ := rounding pos sm
  exact ⟨by rintro ⟨f,g,H⟩; exact H.probe.equation hx hy hk,
    fun len => ⟨_,_,place_station pos sm hp hs tp ts hx hy len⟩⟩

end VertexDecision.Lock.Plate

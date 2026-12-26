import VertexDecision.BayShield

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

namespace Design

variable (D : Design Q s) {k : RodKind}

theorem station_limits {o : Bool} {f : Front} {x : V2}
    (e : describe Q (s^4) p = .station o f) (fix : solid Q p)
    (q : Near (1/1000) (D.pos (home Q p)-D.pos z.left)) (a : Fin 8)
    (h : x ∈ D.region p) :
    Near (23/10) (x-(D.atPin z a+localCenter Q p z a)) ∧
    Near (31/10) (x-(D.atPin z a + (localCenter Q p z a + (2:ℝ) • (posts Q p).up.unit))) := by
  have w := describe_ok Q D.scale p
  rw [e] at w
  rw [D.region_fixed fix,e,offsetBy,Set.image_image] at h
  obtain ⟨t,ht,rfl⟩ := h
  have limits : |t.1| ≤ 5+1/20 ∧ 0 ≤ t.2 ∧ t.2 ≤ 8+1/20 := by
    rcases station_zone (f := f) (own:=o) D.tiny.1 D.tiny.sm w ht with rfl|⟨b,c,d⟩
    · norm_num
    exact ⟨b.trans (by cases f <;> norm_num [Front.radius]),c.le,d⟩
  simp only [Near,abs_le,Prod.fst_sub,Prod.snd_sub] at q limits
  rw [localCenter,pointOf,atPin,Post.placeAt]
  cases (posts Q p).up <;>
    simp [Near,abs_le,keyMap,world,place,east,Pole.unit,E,N] <;> repeat' apply And.intro
  all_goals linarith

theorem Intrusion.close (h : D.Intrusion u p w c z a k)
    (l : ∀ x ∈ D.region p, Near (23/10) (x-(D.atPin z a+localCenter Q p z a))) :
    Near (23/10+52/100) (convertPt (relPin Q u w z a)-localCenter Q p z a) := by
  have b : ∀ x ∈ D.screen u w c, Near (52/100)
      (x-(D.atPin z a+localCenter Q p z a+(convertPt (relPin Q u w z a)-localCenter Q p z a))) := by
    rw [add_assoc,add_sub_cancel]
    exact h.beam
  exact cage h.bad b l

theorem regular_stop {o : Bool} {f : Front} (h : D.Intrusion u p w c z a k)
    (e : describe Q (s^4) p = .station o f) (fix : solid Q p)
    (q : Near (1/1000) (D.pos (home Q p) - D.pos z.left))
    (m : localCenter Q p z a + (2:ℝ) • (posts Q p).up.unit = 0) (kind : k ≠ .bar) : False := by
  have r := fun x hx => D.station_limits e fix q a (x:=x) hx
  rw [m,add_zero] at r
  have C : localCenter Q p z a = -((2:ℝ) • (posts Q p).up.unit) := eq_neg_of_add_eq_zero_left m
  apply mask_regular h.mask kind _ (h.far fix) (cage h.bad h.beam (fun x hx => (r x hx).2))
    (h.close D (fun x hx => (r x hx).1))
  rw [C]
  cases (posts Q p).up <;> norm_num [Pole.unit,E,N]

theorem stop_panel (use : z.used (n+3*m)) (e : code Q z a = some (.check t)) (l : Bool)
    (h : D.Intrusion u (checkedPlate use e l) w c z a .compare) : False := by
  let p : Port := ⟨z,a,l⟩
  apply D.regular_stop (o:=true) (f:=.test (if l then 0 else t.rise (s^4)) t.skew)
    h rfl rfl (D.pin_offset use a l) _ (by decide)
  change center ((poleAt p).ray 1 + p.base) - center p.base + (2:ℝ) • (flip (poleAt p)).unit = 0
  cases poleAt p <;> apply Prod.ext <;> simp [center,Pole.ray,flip,Pole.unit,E,N] <;> ring

theorem stop_tip (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) (l : Bool)
    (h : D.Intrusion u (hPlate use e l 7) w c z 3 .hinge) : False := by
  apply D.regular_stop (o:=true) (f:=.tether) h rfl rfl (D.pin_offset use 3 l) _ (by decide)
  change center (sitePost z l 7).pt - focus z 3 + (2:ℝ) • (sitePost z l 7).up.unit = 0
  cases l <;> apply Prod.ext <;>
    simp [sitePost,Post.offset,hingePost,center,focus,Port.base,firstPort,Pole.unit,E,N] <;> ring

theorem stop_jaw (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) (l f : Bool)
    (h : D.Intrusion u (composite use e l (bankNo l (.inl f))) w c z 0 .bar) : False := by
  let p := composite use e l (bankNo l (.inl f))
  have e' : describe Q (s^4) p = .station true (.jaw (!l) f) := by cases f <;> rfl
  have fix : solid Q p := bank_fixed l (.inl f)
  have r := fun x hx => D.station_limits e' fix (D.pin_offset use 0 l) 0 (x:=x) hx
  have k : |(localCenter Q p z 0).1|=2 ∧ |(localCenter Q p z 0).2|=50 := by
    change |(center (bankAt z l (.inl f)).pt - focus z 0).1|=2 ∧
      |(center (bankAt z l (.inl f)).pt - focus z 0).2|=50
    cases l <;> cases f <;>
      norm_num [bankAt,Post.offset,bankPost,bankNo,center,focus,firstPort,Port.base,
        abs_eq (by norm_num : (0:ℝ)≤2),abs_eq (by norm_num : (0:ℝ)≤50)]
    all_goals constructor <;> first | left; ring1 | right; ring1
  have width : ∀ x ∈ D.region p, |x.1-(D.atPin z 0).1| ≤ 31/10 ∧
      |x.2-(D.atPin z 0).2| ≤ 53 := by
    have eq : (localCenter Q p z 0 + (2:ℝ) • (posts Q p).up.unit).1 = 0 := by
      change (center (bankAt z l (.inl f)).pt-focus z 0+(2:ℝ) • (bankAt z l (.inl f)).up.unit).1 = _
      cases f <;> simp [bankAt,Post.offset,bankPost,bankNo,center,focus,firstPort,Port.base,
        Pole.unit,E,N] <;> ring
    intro x hx
    obtain ⟨_,t⟩ := r x hx
    have v := (r x hx).1.2
    have i := abs_le.mp (le_of_eq k.2)
    simp only [Near,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,abs_le,eq] at t v ⊢
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨x,y⟩ := cage h.bad h.beam width
  exact mask_jaw h.mask k (h.far fix) x y (h.close D (fun x hx => (r x hx).1))

end Design
end VertexDecision.Trace.Build

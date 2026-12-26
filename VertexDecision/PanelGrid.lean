import VertexDecision.Equipment

noncomputable section
namespace VertexDecision.Trace
open VertexDecision.Array Flare Slide Lock.Plate

variable {n m i j : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ}
  {F W : Bodies} {p : Map} {t : VertexDecision.Array.Task}

theorem extent (r : Scale s k) :
    |k/2| ≤ 1/1000 ∧ |2*k| ≤ 1/1000 ∧ |k| ≤ 1/1000 := by
  simp only [abs_le]
  repeat' apply And.intro
  all_goals linarith [r.positive,r.tiny]

theorem Equipped.cell (h : Tiny s) (e : Equipped Q F W s k)
    (a : i < n+3*m) (b : j < n+3*m) : lowerCell F W s i j :=
  ⟨(e.pins.half i a j b).read h.1 h.sm,(e.columns i a j b).read,(e.lower i a j b).read⟩

theorem Equipped.frame (h : Tiny s) (r : Scale s k) (e : Equipped Q F W s k) :
    Frame s F (n+3*m) := by
  refine ⟨r.drift,e.pins.span h,?_⟩
  rintro (_|i) a j b nz
  · exact (nz rfl).elim
  obtain ⟨t,u,_⟩ := e.cell h a b
  exact .inr ⟨W i j,t,u⟩

theorem Equipped.test (h : Tiny s) (r : Scale s k) (e : Equipped Q F W s k)
    (a : t ∈ schedule Q) : t.test (shifts F) k := by
  have f := e.frame h r
  have g := e.extra _ (requested a) t (VertexDecision.Array.Task.get a)
  have d := legal Q a
  cases t with
  | unit i =>
    have eq := (stops_iff h (f.difference i d.2).1 (extent r).2.2 (extent r).2.2).mp g
    exact le_antisymm eq.2 eq.1
  | diagonal i j =>
    exact f.one d.1 d.2 (Inclined.read g)
  | sum i j =>
    have l : i+1 < n+3*m ∧ j < n+3*m := d
    obtain ⟨a,b,c⟩ := e.cell h (show i < n+3*m by omega) l.2
    exact f.two l.1 l.2 ⟨W i j,a,b,c,Inclined.read g⟩
  | bar i j long =>
    obtain ⟨_,_,a⟩ := g
    exact a.probe.read

theorem Equipped.sound (h : Tiny s) (r : Scale s k) (e : Equipped Q F W s k) :
    Satisfiable Q := by
  have f := e.frame h r
  apply read r.positive r.tiny (p := shifts F)
  refine ⟨f.slides,?_,f.difference,(schedule_iff Q _ _).mp (fun _ a => e.test h r a)⟩
  intro i
  have g : i.val < n+3*m := by omega
  obtain ⟨l,u⟩ := e.masters i
  have x := (stops_iff h (f.difference i.val g).1 (extent r).1 (extent r).2.1).mp l
  exact ⟨x.1,x.2,f.one g g u.read⟩

theorem operate (h : Tiny s) (r : Scale s k) (b : Board Q F W s k) (a : t ∈ schedule Q) :
    operation F W s k t := by
  have f := b.frame r
  have g := b.tasks t a
  have d := legal Q a
  cases t with
  | unit i =>
    apply (stops_iff h (f.difference i d.2).1 (extent r).2.2 (extent r).2.2).mpr
    exact ⟨(fixedStop.eq g).ge,(fixedStop.eq g).le⟩
  | diagonal i j =>
    exact incline h _ (f.one d.1 d.2 g)
  | sum i j =>
    have l : i+1 < n+3*m ∧ j < n+3*m := d
    have w := (around_cell r b (show i < n+3*m by omega) l.2).2.2 l.1
    exact incline h _ (Tie.projection w g)
  | bar i j long =>
    have l : i < n+3*m ∧ j < n+3*m := d
    have dx := f.slides.diff l.1 l.2
    have u := (f.difference i l.1).1
    have v := (f.difference j l.2).2
    have x : |(delta (shifts F) i j).1| ≤ 1/10000000 := by rw [dx]; exact u
    have y : |(delta (shifts F) i j).2| ≤ 1/10000 := by rw [dx]; exact v.trans (by norm_num)
    have z : |(if long then k else 0)| ≤ 1/1000 := by
      split
      · exact (extent r).2.2
      · norm_num
    exact (bar_station_iff h.1 h.sm x y z).mpr ((Socket.test_iff x y z).mp g)

theorem equip (h : Tiny s) (r : Scale s k) (g : Layout Q p k) (l : Local p (n+3*m) k) :
    Equipped Q (bodies p) (bodies (extra p)) s k := by
  have b := build_board r g l
  refine ⟨braces h r g.1 l,?_,?_,?_,fun _ _ _ e => operate h r b
    (VertexDecision.Array.Task.source e).1⟩
  · intro i a j d
    exact upright h _ (around_cell r b a d).1
  · intro i a j d
    exact incline h _ (around_cell r b a d).2.1
  · intro i
    have e : i.val < n+3*m := by omega
    rw [shifts_bodies]
    obtain ⟨a,b,c⟩ := g.2.1 i
    exact ⟨(stops_iff h (g.2.2.1 i.val e).1 (extent r).1 (extent r).2.1).mpr ⟨a,b⟩,
      incline h _ c⟩

theorem equipment_iff (Q : Fin m → Equation (Fin n)) (h : Tiny s) (r : Scale s k) :
    Satisfiable Q ↔ ∃ F W, Equipped Q F W s k ∧ Packed (n+3*m) designs s F W := by
  constructor
  · intro a
    obtain ⟨p,g,l,_⟩ := realize r.positive r.tiny a
    exact ⟨_,_,equip h r g l,pack r (build_board r g l) designs⟩
  · rintro ⟨_,_,e,_⟩
    exact e.sound h r

theorem panels_iff {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V)
    (h : Tiny s) : (∃ x, t.eval x) ↔
      ∃ F W, Equipped (Reduction.generate t).equations F W s (s^4) ∧
        Packed (Reduction.generate t).side designs s F W :=
  (Reduction.equations_iff t).trans (equipment_iff _ h (Scale.fourth h.1 h.sm))

end VertexDecision.Trace

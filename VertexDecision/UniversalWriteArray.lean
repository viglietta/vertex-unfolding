import VertexDecision.UniversalWriteClear
import VertexDecision.Install

noncomputable section
namespace VertexDecision.UniversalWrite
open Flare Lock Lock.Plate

def shifted (A : Set V2) (a : V2) (t : ℝ) :=
  convexHull ℝ ((fun x => x + t • a) '' A)

theorem still (A : Set V2) (t : ℝ) : shifted A 0 t = convexHull ℝ A := by
  simp [shifted]

theorem Spread.opened {A B : Set V2} {a b : V2} {t : ℝ} (h : Spread A B a b) (gt : 0 < t) :
    Disjoint (shifted A a t) (shifted B b t) := by
  obtain ⟨n,r,step,left,right⟩ := h.line
  have eq (x y : V2) : dot2 n (x + t • y) = dot2 n x + t * dot2 n y := by
    simp [dot2]
    ring
  apply Set.disjoint_left.mpr
  intro z l d
  have lo : dot2 n z ≤ r + t * dot2 n a := by
    apply hull_bound _ l
    rintro _ ⟨x,hx,rfl⟩
    rw [eq]
    exact add_le_add (left _ hx) le_rfl
  have hi : dot2 (-n) z ≤ -(r + t * dot2 n b) := by
    apply hull_bound _ d
    rintro _ ⟨x,hx,rfl⟩
    rw [show dot2 (-n) (x+t • b) = -dot2 n (x+t • b) by simp [dot2]; ring,eq]
    exact neg_le_neg (add_le_add (right _ hx) le_rfl)
  rw [show dot2 (-n) z = -dot2 n z by simp [dot2]; ring] at hi
  linarith only [hi,lo,mul_lt_mul_of_pos_left step gt]

def lowJaw (s t : ℝ) (f : Bool) :=
  shifted (jaw s 0 false f) (if f then 0 else (1,0)) t
def highJaw (s t : ℝ) (d : V2) (f : Bool) :=
  shifted (jaw s d true f) (hand f,0) t

structure StrictStation (s h r t : ℝ) (d : V2) : Prop where
  lower : Disjoint (lowJaw s t true) (lowJaw s t false)
  upper : Disjoint (highJaw s t d true) (highJaw s t d false)
  cross : ∀ i j, Disjoint (lowJaw s t i) (highJaw s t d j)
  pin : convexHull ℝ (rectangle h d) ∩ lowJaw s t true = {0}
  tip : convexHull ℝ (rectangle h d) ∩ convexHull ℝ (triangleEnd r d) = {d}
  right : Disjoint (convexHull ℝ (rectangle h d)) (lowJaw s t false)
  bar : ∀ i, Disjoint (convexHull ℝ (rectangle h d)) (highJaw s t d i)
  cap : ∀ i, Disjoint (convexHull ℝ (triangleEnd r d)) (highJaw s t d i)
  away : ∀ i, Disjoint (lowJaw s t i) (convexHull ℝ (triangleEnd r d))

theorem SocketClear.opened {s h r t : ℝ} {d : V2} (h0 : SocketClear s h r d)
    (pos : 0 < s) (sm : s ≤ 1/10000) (tp : 0 < r) (ts : r ≤ 1/100)
    (lo : 99 ≤ d.2) (ht : 0 < t) : StrictStation s h r t d := by
  have low (i) {z} (hz : z ∈ lowJaw s t i) : z.2 ≤ 21/10 := by
    apply hull_heights _ hz
    rintro _ ⟨x,hx,rfl⟩
    have b := (jaw_height pos sm 0 false i).1 x hx
    cases i <;> simpa using b
  have high (j) {z} (hz : z ∈ highJaw s t d j) : d.2 - 21/10 ≤ z.2 := by
    apply hull_depth _ hz
    rintro _ ⟨x,hx,rfl⟩
    simpa using (jaw_height pos sm d true j).2 x hx
  refine ⟨h0.basePair.opened ht,h0.tipPair.opened ht,?_,?_,h0.tipPin,?_,?_,?_,?_⟩
  · intro i j
    exact Set.disjoint_left.mpr fun z x y => by linarith only [low i x,high j y,lo]
  · simpa only [lowJaw,ite_true,still] using h0.footPin
  · simpa only [still,lowJaw,Bool.false_eq_true,ite_false] using h0.lower.opened ht
  · intro i
    simpa only [still,highJaw] using (h0.upper i).opened ht
  · intro i
    simpa only [still,highJaw] using (h0.cap i).opened ht
  intro i
  apply Set.disjoint_left.mpr
  intro z x y
  have b := hull_depth (fun _ q => sub_nonneg.mp (hat_limits tp ts q).2.1) y
  linarith only [low i x,b,lo]

end VertexDecision.UniversalWrite

namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array VertexDecision.UniversalWrite

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot}
    {a : Fin 8} {t : Test} {b : Bool}

namespace Design

variable (D : Design Q s)

theorem compare_spread (use : z.used (n+3*m)) (e : code Q z a = some (.check t)) :
    Spread (D.tests z a t true) (D.tests z a t false) 0 (V z a) := by
  have r : |t.rise (s^4)| ≤ 1/10 := by
    cases t <;> simp only [Test.rise,abs_le] <;> constructor <;>
      linarith [D.scale.positive,D.scale.tiny]
  have k : |t.skew| ≤ 1 := by cases t <;> norm_num [Test.skew]
  have q : Slide.Axes (U z a) (V z a) := by
    unfold U V Port.tangent
    rcases (firstPort z a).aligned with v|v|v|v <;>
      rw [v] <;> constructor <;> norm_num [dot2,sq2,E,N,perp]
  simp only [tests,Port.checks,Port.panel,zero_smul,sub_zero,
    Port.peer_outward,Port.peer_tangent,D.finish,D.start]
  apply Spread.comparison D.tiny.1 D.tiny.sm q r k
  have h := D.pass use e
  unfold Pass at h
  simp only [V,U,dot2,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add] at h ⊢
  linarith

theorem bar_strict (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b))
    {τ : ℝ} (gt : 0 < τ) :
    StrictStation s ((Lock.delta s)^2) (Lock.delta s) τ (D.postBar z) := by
  obtain ⟨_,i,j,rfl,_⟩ := bar_key e
  have x : |(D.postBar (.diagonal i j)).1| ≤ 1/10000000 := by
    rw [postBar,D.diag use.1 use.2]
    exact (D.sx use.1).trans (by linarith [D.scale.drift])
  have y : |(D.diff (.diagonal i j)).2| ≤ 1/10000 := by
    rw [D.diag use.1 use.2]
    exact (D.sy use.2).trans (by linarith [D.scale.drift])
  have lo : 99 ≤ (D.postBar (.diagonal i j)).2 := by
    simp only [postBar,hub]
    linarith [(abs_le.mp y).1]
  have hi : (D.postBar (.diagonal i j)).2 ≤ 101 := by
    simp only [postBar,hub]
    linarith [(abs_le.mp y).2]
  obtain ⟨hp,hs,tp,ts⟩ := rounding D.tiny.1 D.tiny.sm
  exact (all_clear D.tiny.1 D.tiny.sm hp hs tp ts x lo hi).opened
    D.tiny.1 D.tiny.sm tp ts lo gt

def Stations (τ : ℝ) : Prop :=
  (∀ z, z.used (n+3*m) → ∀ a t, code Q z a = some (.check t) →
    Disjoint (convexHull ℝ (D.tests z a t true)) (UniversalWrite.shifted (D.tests z a t false) (V z a) τ)) ∧
  (∀ z, z.used (n+3*m) → ∀ b, code Q z 0 = some (.bar b) →
    StrictStation s ((Lock.delta s)^2) (Lock.delta s) τ (D.postBar z))

theorem stations {τ : ℝ} (gt : 0 < τ) : D.Stations τ := by
  refine ⟨?_,fun _ use _ e => D.bar_strict use e gt⟩
  intro z use a t e
  simpa only [still] using (D.compare_spread use e).opened gt

end Design

theorem written_stations {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V)
    (tiny : Tiny s) :
    (∃ x, t.eval x) ↔ ∃ D : Design (Reduction.generate t).equations s,
      Installed (describe (Reduction.generate t).equations (s^4)) s
        (graph (Reduction.generate t).equations) (socket (Reduction.generate t).equations)
        D.assembly ∧ ∀ τ : ℝ, 0 < τ → D.Stations τ := by
  constructor
  · intro h
    obtain ⟨D⟩ := design tiny ((Reduction.equations_iff t).mp h)
    exact ⟨D,D.installed,fun _ e => D.stations e⟩
  rintro ⟨D,h,_⟩
  exact (installed_real_iff t tiny).mp ⟨D.assembly,h⟩

end VertexDecision.Trace.Build

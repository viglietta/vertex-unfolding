import VertexDecision.ChecksReady

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}

namespace Design

variable (D : Design Q s)

def tests (z : Slot) (a : Fin 8) (t : Test) :=
  (firstPort z a).checks D.F D.W s (t.rise (s^4)) t.skew

theorem tests_fit (use : z.used (n+3*m)) (e : code Q z a = some (.check t)) :
    Fits (firstPort z a) D.F D.W .compare (D.tests z a t) := by
  have r : |t.rise (s^4)| ≤ 1/10 := by
    cases t <;> simp only [Test.rise,abs_le] <;> constructor <;>
      linarith [D.scale.positive,D.scale.tiny]
  have k : |t.skew| ≤ 1 := by cases t <;> norm_num [Test.skew]
  have p : Near 1 ((firstPort z a).jump D.F D.W) := by
    rw [D.delta]
    exact ⟨(D.close use).1.trans (by norm_num),(D.close use).2.trans (by norm_num)⟩
  have q : Slide.Axes (U z a) (V z a) := by
    unfold U V Port.tangent
    rcases (firstPort z a).aligned with v|v|v|v <;>
      rw [v] <;> constructor <;> norm_num [dot2,sq2,E,N,perp]
  apply Port.checks_fit D.tiny.1 D.tiny.sm r k p
  unfold Port.panel
  rw [zero_smul,sub_zero,Port.peer_outward,Port.peer_tangent,D.finish,D.start]
  change facing s (D.atPin z a) (U z a) (V z a)
    (D.atPin z a+D.diff z - t.rise (s^4) • V z a) (U z a) (V z a) (t.rise (s^4)) t.skew
  apply facing.create D.tiny.1 D.tiny.sm q r k
  have h := D.pass use e
  unfold Pass at h
  simp only [dot2,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at h ⊢
  linarith

def gap (z : Slot) := ((D.diff z).1,(D.diff z).2-2*s^2)

def LegalBend (z : Slot) (x : V2) :=
  Rig s ((Lock.delta s)^2) (D.gap z) E N x (path 0 x) (path (D.gap z) x) ∧
    Fits (firstPort z 3) D.F D.W .hinge ((firstPort z 3).unionHinge D.F D.W s
      ((Lock.delta s)^2) (path 0 x) (path (D.gap z) x))

theorem bend_exists (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) :
    ∃ x, D.LegalBend z x := by
  have k : (firstPort z 3).outward = N := by
    obtain ⟨u,rfl⟩ := hPair use e
    rcases u with (j|ij)|ij <;> rfl
  have h := Port.assemble_hinge D.tiny.1 D.tiny.sm k (F := D.F) (W := D.W)
    (by rw [D.delta]; exact (D.pinBay use e).1)
  simpa only [LegalBend,Port.drop,D.delta,gap] using h

open scoped Classical in
def bend (z : Slot) := if u : ∃ x, D.LegalBend z x then Classical.choose u else 0

theorem bending (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) :
    D.LegalBend z (D.bend z) := by
  rw [bend,dite_eq_left (D.bend_exists use e)]
  exact Classical.choose_spec _

def hinges (z : Slot) := (firstPort z 3).unionHinge D.F D.W s ((Lock.delta s)^2)
  (path 0 (D.bend z)) (path (D.gap z) (D.bend z))

def postBar (z : Slot) := hub (D.diff z).1 (D.diff z).2

def bars (z : Slot) :=
  (firstPort z 0).unionBar D.F D.W s ((Lock.delta s)^2) (Lock.delta s)
    (footpath (D.postBar z)) (hat (D.postBar z))

theorem bar_key (e : code Q z a = some (.bar b)) :
    a = 0 ∧ ∃ i j, z = .diagonal i j ∧
      VertexDecision.Array.Task.choose Q z = some (.bar i j b) := by
  cases z with
  | diagonal i j =>
    simp only [code,pair] at e
    split at e
    · split at e <;> simp at e
    split at e
    · split at e <;> simp at e
      subst b
      rename_i x y b _ _ c _
      have h := (VertexDecision.Array.Task.source c).2
      exact ⟨by assumption,_,_,h.symm,c⟩
    · split at e <;> simp at e
    · contradiction
  | _ => simp only [code,testPin,pair] at e; split_ifs at e <;> simp at e

theorem bars_ready (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) :
    BarStation s ((Lock.delta s)^2) (Lock.delta s) (if b then s^4 else 0)
      (D.diff z).1 (D.diff z).2 (footpath (D.postBar z)) (hat (D.postBar z)) ∧
    Fits (firstPort z 0) D.F D.W .bar (D.bars z) := by
  obtain ⟨_,i,j,rfl,h⟩ := bar_key e
  have p : (firstPort (.diagonal i j) 0).outward = -N := by
    norm_num [firstPort,Port.outward,Port.direction,choice,designs,Slot.swap,Pole.unit,N]
  have x : |(D.diff (.diagonal i j)).1| ≤ 1/10000000 := by
    rw [D.diag use.1 use.2]; exact (D.sx use.1).trans (by linarith [D.scale.drift])
  have y : |(D.diff (.diagonal i j)).2| ≤ 1/10000 := by
    rw [D.diag use.1 use.2]; exact (D.sy use.2).trans (by linarith [D.scale.drift])
  have k : |if b then s^4 else 0| ≤ 1/1000 := by
    split <;> rw [abs_le] <;> constructor <;> linarith [D.scale.tiny,D.scale.positive]
  have r : VertexDecision.Socket.Test (D.diff (.diagonal i j)).1 (D.diff (.diagonal i j)).2
      (if b then s^4 else 0) := by
    simp only [diff,Slot.left,Slot.right,pos_main]
    exact D.requested h
  obtain ⟨hp,hs,tp,ts⟩ := rounding D.tiny.1 D.tiny.sm
  have q := place_station D.tiny.1 D.tiny.sm hp hs tp ts x y
    ((VertexDecision.Socket.test_iff x y k).mp r)
  refine ⟨q,?_⟩
  unfold bars postBar
  rw [← D.delta (.diagonal i j) 0]
  exact Port.bar_fit D.tiny.1 D.tiny.sm p hp hs tp ts (by rw [D.delta]; exact x)
    (by rw [D.delta]; exact y) (by rw [D.delta]; exact q)

end Design
end VertexDecision.Trace.Build

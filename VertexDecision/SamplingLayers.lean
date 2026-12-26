import VertexDecision.ScaleGap

noncomputable section
namespace VertexDecision.Sampling
open Filter Topology

def weight (h v l d r : ℝ) (i : Mon) :=
  r^i.1*(d^i.2.1*(l^i.2.2.1*(v^i.2.2.2.1*h^i.2.2.2.2)))

structure Layer (N : ℕ) (h v l d r : ℝ) : Prop where
  ha : Gap N 1 h
  va : Gap N (h^N) v
  la : Gap N (v^N*h^N) l
  da : Gap N (l^N*(v^N*h^N)) d
  ra : Gap N (d^N*(l^N*(v^N*h^N))) r

variable {N : ℕ} {h v l d r h' v' l' d' r' : ℝ}

theorem Layer.weights (a : Layer N h v l d r) : Weights (weight h v l d r) := by
  constructor
  · simp [weight]
  · intro i j
    simp only [weight,Prod.fst_add,Prod.snd_add,pow_add]
    ring
  · intro i
    obtain ⟨A,B,C,D,E⟩ := a
    have := A.1
    have := B.1
    have := C.1
    have := D.1
    have := E.1
    unfold weight
    positivity

theorem Layer.compare (a : Layer N h v l d r) (b : Layer N h' v' l' d' r') :
    Matched N (weight h v l d r) (weight h' v' l' d' r') := by
  have m := ((((Strong.base a.ha b.ha).extend a.va b.va).extend a.la b.la).extend
    a.da b.da).extend a.ra b.ra
  refine ⟨a.weights,b.weights,fun i j x y e => m.2 i j ?_ ?_ e⟩
  · simpa only [deg,add_assoc,id] using x
  · simpa only [deg,add_assoc,id] using y

def connect (h v l d r h' v' l' d' r' : ℝ) : Seeds :=
  fun x y => (x=h ∧ y=h') ∨ (x=v ∧ y=v') ∨ (x=l ∧ y=l') ∨ (x=d ∧ y=d') ∨ (x=r ∧ y=r')

theorem Layer.agree (a : Layer N h v l d r) (b : Layer N h' v' l' d' r') :
    Agrees (connect h v l d r h' v' l' d' r') N := by
  apply (a.compare b).agrees
  intro x y s
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(0,0,0,0,1),by simp [deg,weight]⟩
  · exact ⟨(0,0,0,1,0),by simp [deg,weight]⟩
  · exact ⟨(0,0,1,0,0),by simp [deg,weight]⟩
  · exact ⟨(0,1,0,0,0),by simp [deg,weight]⟩
  · exact ⟨(1,0,0,0,0),by simp [deg,weight]⟩

theorem tiny (N : ℕ) {x : ℝ} (p : 0 < x) : ∀ᶠ y in 𝓝[>] (0:ℝ), Gap N x y := by
  have t : ∀ᶠ y in 𝓝[>] (0:ℝ), y < min 1 (x/2^(N+1)) := (gt_mem_nhds (show (0:ℝ) < min 1 (x/2^(N+1)) by exact lt_min one_pos (by positivity)) :
    ∀ᶠ y in 𝓝 (0:ℝ), y < min 1 (x/2^(N+1))).filter_mono nhdsWithin_le_nhds
  filter_upwards [t,self_mem_nhdsWithin] with y h hy
  exact ⟨hy,(lt_min_iff.mp h).1.le,((lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp h).2).le⟩

theorem layers (N : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ v : ℝ in 𝓝[>] 0, ∀ᶠ l : ℝ in 𝓝[>] 0,
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, Layer N h v l d r := by
  filter_upwards [tiny N one_pos] with h a
  have := a.1
  filter_upwards [tiny N (pow_pos a.1 N)] with v b
  have := b.1
  filter_upwards [tiny N (show 0 < v^N*h^N by positivity)] with l c
  have := c.1
  filter_upwards [tiny N (show 0 < l^N*(v^N*h^N) by positivity)] with d e
  have := e.1
  filter_upwards [tiny N (show 0 < d^N*(l^N*(v^N*h^N)) by positivity)] with r f
  exact ⟨a,b,c,e,f⟩

end VertexDecision.Sampling

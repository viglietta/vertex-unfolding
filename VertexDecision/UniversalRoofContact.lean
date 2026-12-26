import VertexDecision.UniversalRoofCarve

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare FrameRecover Variants StrictTree
open scoped Classical
set_option maxHeartbeats 600000
set_option Elab.async false

variable {V F W G : Type}
    {u : F → V → Prop} {v : G → W → Prop}
    {a : V → V → Prop} {b : W → W → Prop}
    (e : F ≃ G) (n : V ≃ W)
    (inc : ∀ i j, u i j ↔ v (e i) (n j))
    (adj : ∀ i j, a i j ↔ b (n i) (n j))

open Relation

def planar (z : G → W → V2) (i : F) (x : V) := z (e i) (n x)

def meetings (j : W → G → G → Prop) (x : V) (i k : F) := j (n x) (e i) (e k)

include inc in
theorem groups_pull {z : G → W → V2} {j : W → G → G → Prop}
    (h : Groups v z j) : Groups u (planar e n z) (meetings e n j) := by
  refine ⟨fun x f m => h.reflexive (n x) (e f) ((inc _ _).mp m),
    fun _ _ _ m => h.symmetric _ _ _ m,fun _ _ _ _ m k => h.transitive _ _ _ _ m k,?_,?_⟩
  · intro x i k p
    obtain ⟨l,r,eq⟩ := h.matchAt (n x) (e i) (e k) p
    exact ⟨(inc _ _).mpr l,(inc _ _).mpr r,eq⟩
  intro i k
  have z := h.connected (e i) (e k)
  have rule : ∀ a b, (∃ x, j x a b) → ∃ x, meetings e n j x (e.symm a) (e.symm b) := by
    rintro a b ⟨x,m⟩
    exact ⟨n.symm x,by simpa only [meetings,Equiv.apply_symm_apply]⟩
  simpa only [Function.onFun,Equiv.symm_apply_apply] using ReflTransGen.lift
    (p:=fun i k => ∃ x, meetings e n j x i k) e.symm rule _ _ z

theorem surface_pull {d : Frame G W} {j : W → G → G → Prop} (h : OnSurface d j) :
    OnSurface (renameFrame e n d) (meetings e n j) := by
  intro x i k r s
  exact h (n x) (e i) (e k) (e r) (e s)

theorem up_pull {d : Frame G W} {z : G → W → V2} (h : Up d z) :
    Up (renameFrame e n d) (planar e n z) := by
  intro i
  simpa only [planar,renameFrame,Equiv.apply_symm_apply] using h (e i)

include inc in
theorem metric_pull {p : V → V3} {q : W → V3} {z : G → W → V2}
    (eq : ∀ x, p x = q (n x)) (m : StrictTree.Metric q v z) : StrictTree.Metric p u (planar e n z) := by
  intro i x y fx fy
  rw [eq x,eq y]
  exact m _ _ _ ((inc _ _).mp fx) ((inc _ _).mp fy)

include inc in
theorem exact_pull {z : G → W → V2} {T : StrictTree.Tree G} (s : Exact v z T) :
    Exact u (planar e n z) (renameTree e T) := by
  have same (i : F) : StrictTree.corners u (planar e n z) i = StrictTree.corners v z (e i) := by
    ext w
    constructor
    · rintro ⟨x,r,rfl⟩
      exact ⟨n x,(inc _ _).mp r,rfl⟩
    rintro ⟨x,r,rfl⟩
    obtain ⟨y,rfl⟩ := n.surjective x
    exact ⟨y,(inc _ _).mpr r,rfl⟩
  intro i k ne
  rw [renameTree_adj,same,same]
  obtain ⟨adj,sep⟩ := s _ _ (e.injective.ne ne)
  refine ⟨fun h => ?_,sep⟩
  obtain ⟨w,⟨l,r,h⟩,t⟩ := adj h
  obtain ⟨x,rfl⟩ := n.surjective w
  exact ⟨x,⟨(inc _ _).mpr l,(inc _ _).mpr r,h⟩,t⟩

end VertexDecision.Universal.WideTime


import VertexDecision.UniversalFabricSlim
import VertexDecision.UniversalRunRows

noncomputable section
namespace VertexDecision.Universal.Stock
open Flare Tilt Ten Connector Branches

variable {L : ℚ} {j : Bool} {m i : ℕ}

private theorem listed {n : ℕ} (p : Fin n → P2) (i : Fin n) :
    p i ∈ (List.finRange n).map p :=
  List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

theorem origin (L : ℚ) (j : Bool) (m i : ℕ) : ((0,0):P2) ∈ polygon L j m i := by
  unfold polygon
  split
  · refine List.mem_map.mpr ⟨if j then 3 else 1,List.mem_finRange _,?_⟩
    cases j <;> norm_num [endFace,base,socket]
  split
  · refine List.mem_map.mpr ⟨1,List.mem_finRange _,?_⟩
    norm_num [shifted,Shape.Vdata]
  split
  · refine List.mem_map.mpr ⟨1,List.mem_finRange _,?_⟩
    norm_num [shifted,Shape.Udata]
  refine List.mem_map.mpr ⟨1,List.mem_finRange _,?_⟩
  norm_num [lead,Narrow.model,Narrow.changeY]

theorem exit_pin (hi : i ≤ m+2) (L : ℚ) (j : Bool) :
    attachment L j m i ∈ polygon L j m i := by
  unfold polygon attachment
  rw [ite_eq_right (show i ≠ m+3 by omega)]
  split
  · refine List.mem_map.mpr ⟨3,List.mem_finRange _,?_⟩
    norm_num [shifted,Shape.Vdata]
    ring
  split
  · refine List.mem_map.mpr ⟨3,List.mem_finRange _,?_⟩
    norm_num [shifted,Shape.Udata]
  refine List.mem_map.mpr ⟨3,List.mem_finRange _,?_⟩
  norm_num [lead,Narrow.model,Narrow.changeY]

def cloud (l : List P2) := {z | ∃ q ∈ l, real2 q = z}

theorem layout {D : ℕ → Set V2} (big : (40000:ℚ) ≤ L)
    (cv : ∀ i, i ≤ m+3 → Convex ℝ (D i))
    (atD : ∀ i, i ≤ m+3 → cloud (polygon L j m i) ⊆ D i) :
    World.Layout D m L j := by
  refine ⟨by exact_mod_cast big,cv,?_,?_,?_,?_⟩
  · intro i hi n
    refine atD i (by omega) ⟨lead n,?_,lead_real _⟩
    rw [polygon,ite_eq_right (show i ≠ m+3 by omega),ite_eq_right (show i ≠ m+2 by omega),
      ite_eq_right (show i ≠ m+1 by omega)]
    exact listed _ _
  · intro n
    refine atD _ (by omega) ⟨_,?_,shifted_real Shape.Udata L j n⟩
    rw [polygon,ite_eq_right (show m+1 ≠ m+3 by omega),ite_eq_right (show m+1 ≠ m+2 by omega),
      ite_eq_left rfl]
    exact listed _ _
  · intro n
    refine atD _ (by omega) ⟨_,?_,shifted_real Shape.Vdata L j n⟩
    rw [polygon,ite_eq_right (show m+2 ≠ m+3 by omega),ite_eq_left rfl]
    exact listed _ _
  intro n
  refine atD _ le_rfl ⟨_,?_,end_real L j n⟩
  rw [polygon,ite_eq_left rfl]
  exact listed _ _

def hull (l : List P2) := convexHull ℝ (cloud l)

theorem pattern (big : (40000:ℚ) ≤ L) (m : ℕ) (j : Bool) :
    World.Pattern (fun i => hull (polygon L j m i)) m L (World.key L j) ∧
      World.stop ∈ hull (polygon L j m (m+2)) :=
  (layout big (fun _ _ => convex_convexHull _ _) (fun _ _ => subset_convexHull ℝ _)).pattern

theorem receives {S : Set V2} (h : cloud (VertexMachine.UniversalRun.receiver L) ⊆ S) :
    Fabric.Slim S L := by
  constructor
  · refine h ⟨(-9/4*L,117/80),by simp [VertexMachine.UniversalRun.receiver],?_⟩
    simp [real2]
  · refine h ⟨(-3/2*L,33/40),by simp [VertexMachine.UniversalRun.receiver],?_⟩
    simp [real2]
  · refine h ⟨(0,0),by simp [VertexMachine.UniversalRun.receiver],?_⟩
    ext <;> simp [real2]
  · refine h ⟨(9/4*L,99/80),by simp [VertexMachine.UniversalRun.receiver],?_⟩
    simp [real2]
  refine h ⟨(0,2*L),by simp [VertexMachine.UniversalRun.receiver],?_⟩
  simp [real2]

end VertexDecision.Universal.Stock

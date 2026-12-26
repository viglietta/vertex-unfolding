import VertexDecision.UniversalRunKit

noncomputable section
namespace VertexDecision.Universal.Stock
open Flare Tilt Ten Cap
open VertexMachine.UniversalRun (receiver)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {m : ℕ} {L : ℚ} (big : (40000:ℚ) ≤ L)

def transform (L : ℚ) (j : Bool) := World.chart j (if j then (L:ℝ) else 2*L) (World.key L j)

theorem transform_zero (L : ℚ) (j : Bool) : transform L j 0 = real2 (sidePin L j) := by
  cases j <;> simp [transform,World.chart,World.key,World.mirror,Narrow.signX,
    sidePin,base,socket,real2,small_real,large_real]

theorem transform_iso (L : ℚ) (j : Bool) (x y : V2) :
    sq2 (transform L j x - transform L j y) = sq2 (x-y) := by
  cases j <;> simp [transform,World.chart,World.mirror,Narrow.signX,sq2,dot2]
  ring

theorem socket_corners (m : ℕ) :
    (panel big m (.inl false)).corners = cloud ((List.finRange 10).map (base L)) :=
  coords L m (.inl false)

def terminal (big : (40000:ℚ) ≤ L) (m : ℕ) (j : Bool) :
    World.Plate (kit big m).pins (coord big m) 1 := by
  let a := panel big m (.inl false)
  let s := cloud ((List.finRange 10).map (endFace L j))
  have h : ∀ z ∈ s, transform L j z ∈ a.corners := by
    rintro _ ⟨_,hq,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    rw [transform,chart]
    exact (socket_corners big m).symm ▸
      (show real2 (base L i) ∈ cloud ((List.finRange 10).map (base L)) from
        ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩)
  have w (i : Fin 10) : real2 (endFace L j i) ∈ s :=
    ⟨_,List.mem_map.mpr ⟨_,List.mem_finRange i,rfl⟩,rfl⟩
  refine ⟨a.id,s,fun z => a.loc (transform L j z),fun z hz => a.owner _ (h z hz),?_,?_,?_⟩
  · have b := origin L j m (m+3)
    rw [polygon,ite_eq_left rfl] at b
    exact ⟨_,b,by ext <;> simp [real2]⟩
  · refine ⟨_,w 2,_,w 7,?_⟩
    have p : 0 < (L:ℝ) := by
      exact_mod_cast (by linarith only [big] : (0:ℚ) < L)
    cases j <;> simp [endFace,base,socket,real2,Lock.det] <;>
      intro d <;> nlinarith only [sq_pos_of_pos p,d]
  intro x hx y hy
  exact (a.metric _ (h x hx) _ (h y hy)).trans (transform_iso L j x y)

def chain (big : (40000:ℚ) ≤ L) (m : ℕ) (j : Bool) (i : ℕ) :=
  if h : i < m+3 then panel big m (.inr (j,⟨i,h⟩)) else terminal big m j

theorem chain_id (m : ℕ) (j : Bool) (i : ℕ) : (chain big m j i).id = node m j i := by
  unfold chain node
  split <;> rfl

theorem chain_corners (m : ℕ) (j : Bool) (i : ℕ) (hi : i ≤ m+3) :
    (chain big m j i).corners = cloud (polygon L j m i) := by
  unfold chain
  split
  · exact coords L m (.inr (j,⟨i,by omega⟩))
  rw [polygon,ite_eq_left (by omega)]
  rfl

theorem chain_bond (m : ℕ) (j : Bool) (i : ℕ) (hi : i ≤ m+2) :
    pinMatch (chain big m j i) (chain big m j (i+1)) (attachment L j m i) := by
  let e : Tie m := some (j,⟨i,by omega⟩)
  refine ⟨e,.inl ⟨?_,?_⟩⟩
  · rw [chain,dite_eq_left (show i < m+3 by omega)]
    exact incident big (.inl e)
  have h : (panel big m (node m j (i+1))).loc
      (real2 (if i+1 = m+3 then sidePin L j else (0,0))) =
      (kit big m).pins.pin (.inr e) := incident big (.inr e)
  unfold chain
  split
  · rw [node,dite_eq_left (by omega),ite_eq_right (by omega),
        show real2 (0,0) = 0 by ext <;> simp [real2]] at h
    exact h
  rw [node,dite_eq_right (by omega),ite_eq_left (by omega),← transform_zero] at h
  exact h

def arm (big : (40000:ℚ) ≤ L) (m : ℕ) (j : Bool) :
    Row (panel big m (.inl false)) (panel big m (.inl true)) L m j := by
  refine ⟨chain big m j,?_,?_,fun i hi => (chain_corners big m j i hi).ge,
    chain_bond big m j,(chain_corners big m j _ le_rfl).le,?_⟩
  · intro i n h u
    rw [chain_id,chain_id,node,dite_eq_left (by omega),node]
    split <;> simp
    omega
  · rw [chain_id,node,dite_eq_left (by omega)]
    exact Sum.inl_ne_inr
  intro i
  rw [chain,dite_eq_right (lt_irrefl _)]
  change (panel big m (.inl false)).loc (transform L j (real2 (endFace L j i))) = _
  rw [transform,chart]

def assembly (big : (40000:ℚ) ≤ L) (m : ℕ) :
    Assembly (panel big m (.inl false)) (panel big m (.inl true)) L m := by
  refine ⟨big,zero_lt_one,(socket_corners big m).ge,?_,?_,?_,arm big m⟩
  · exact (coords L m (.inl true)).ge.trans (subset_convexHull ℝ _)
  · refine ⟨none,.inl ⟨incident big (.inl none),?_⟩⟩
    rw [← show real2 (0,0) = 0 by ext <;> simp [real2]]
    exact incident big (.inr none)
  exact fun h => Bool.false_ne_true (Sum.inl.inj h)

theorem precision (m : ℕ) {g : (kit big m).Flag → V2}
    (paper : (kit big m).pins.Copy (coord big m) g) :
    ∃ X Y, (panel big m (.inl false)).Fits g X ∧ (panel big m (.inl true)).Fits g Y ∧
      ∀ i j, 9 * |World.matrix Y i j - World.matrix X i j| <
        RealSystem.Distance.accuracy (m+3) := (assembly big m).precision paper

end VertexDecision.Universal.Stock

import Bridge.Rank
import Bridge.Acyclic
import Bridge.Hinge

namespace Bridge.Regions
open ConvexUnfolding.MaskAdapter SingleCut

def first (M : Mesh) (i : Nat) := (edgeAt M i).face0
def second (M : Mesh) (i : Nat) := (edgeAt M i).face1

def live (h : List Bool) (es : List Nat) := es.filter (fun i => h.getD i false)

def Connected (M : Mesh) (vs es : List Nat) : Prop :=
  ∀ a ∈ vs, ∀ b ∈ vs, Reach (Hinge.adj (first M) (second M) es) a b

def Forest (M : Mesh) (es : List Nat) : Prop :=
  ∀ e ∈ es, ¬ Reach (Hinge.adj (first M) (second M) (es.filter (fun j => j != e)))
    (first M e) (second M e)

variable {M : Mesh} {vs es : List Nat} {rank child parent : Nat → Nat}

structure Ranked (M : Mesh) (vs es : List Nat) (rank child parent : Nat → Nat) : Prop where
  nd : es.Nodup
  ends : ∀ e ∈ es, child e ∈ vs ∧ parent e ∈ vs
  order : ∀ e ∈ es, rank (parent e) < rank (child e)
  uniq : ∀ i ∈ es, ∀ j ∈ es, child i = child j → i = j
  sides : ∀ e ∈ es, Hinge.Pair (child e) (parent e) (first M e) (second M e)

theorem from_mask {h : List Bool} (ok : check M h = true)
    (nd : es.Nodup) (labels : ∀ e ∈ es, e < M.edges.length)
    (ends : ∀ e ∈ es, first M e ∈ vs ∧ second M e ∈ vs) :
    ∃ r c p, Ranked M vs (live h es) r c p := by
  obtain ⟨r,c,p,order,uniq⟩ := Rank.orient M h ok
  have orient : ∀ e ∈ live h es,
      Hinge.Pair (c e) (p e) (first M e) (second M e) ∧ r (p e) < r (c e) :=
    fun e he => order e (labels e (List.mem_filter.mp he).1) (List.mem_filter.mp he).2
  refine ⟨r,c,p,nd.sublist (List.filter_sublist),?_,fun e he => (orient e he).2,?_,
    fun e he => (orient e he).1⟩
  · intro e he
    obtain ⟨a,b⟩ := ends e (List.mem_filter.mp he).1
    rcases (orient e he).1 with ⟨l,t⟩ | ⟨l,t⟩
    · rw [l,t]; exact ⟨a,b⟩
    · rw [l,t]; exact ⟨b,a⟩
  · intro i hi j hj
    obtain ⟨a,b⟩ := List.mem_filter.mp hi
    obtain ⟨d,f⟩ := List.mem_filter.mp hj
    exact uniq i j (labels i a) b (labels j d) f

private theorem map_nd (nd : es.Nodup)
    (unique : ∀ i ∈ es, ∀ j ∈ es, child i = child j → i = j) :
    (es.map child).Nodup := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.nodup_cons]
    constructor
    · intro present
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp present
      have same := unique i (by simp [hi]) e (by simp) eq
      exact fresh (same ▸ hi)
    · exact ih tail (fun i hi j hj => unique i (by simp [hi]) j (by simp [hj]))

namespace Ranked

variable (r : Ranked M vs es rank child parent)
include r

theorem root (v : Nat) (hv : v ∈ vs) :
    ∃ u ∈ vs, u ∉ es.map child ∧ Reach (Hinge.adj (first M) (second M) es) v u := by
  suffices walk : ∀ k a, a ∈ vs → rank a ≤ k →
      ∃ u ∈ vs, u ∉ es.map child ∧ Reach (Hinge.adj (first M) (second M) es) a u from
    walk (rank v) v hv (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ha lim
    by_cases found : a ∈ es.map child
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp found
      have lt := Nat.lt_of_lt_of_le (r.order e he) lim
      obtain ⟨u,hu,fresh,back⟩ := ih _ lt _ (r.ends e he).2 (Nat.le_refl _)
      refine ⟨u,hu,fresh,.step ⟨e,he,?_⟩ back⟩
      rcases r.sides e he with ⟨h,g⟩ | ⟨h,g⟩
      · exact .inl ⟨h.symm,g.symm⟩
      · exact .inr ⟨g.symm,h.symm⟩
    · exact ⟨a,ha,found,.refl _⟩

theorem subset : es.map child ⊆ vs := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact (r.ends i hi).1

theorem capacity (pos : 0 < vs.length) : es.length + 1 ≤ vs.length := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨u,hu,fresh,_⟩ := r.root x hx
  have nd := List.nodup_cons.mpr ⟨fresh,map_nd r.nd r.uniq⟩
  have sub : u :: es.map child ⊆ vs := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact hu
    · exact r.subset h
  simpa using nd.length_le_of_subset sub

theorem disconnected (bad : ¬Connected M vs es) : es.length + 2 ≤ vs.length := by
  apply Classical.byContradiction
  intro small
  apply bad
  intro x hx y hy
  obtain ⟨u,hu,freeU,xu⟩ := r.root x hx
  obtain ⟨v,hv,freeV,yv⟩ := r.root y hy
  have eq : u = v := by
    apply Classical.byContradiction
    intro diff
    have nd : (u :: v :: es.map child).Nodup := by
      rw [List.nodup_cons,List.nodup_cons]
      exact ⟨by simp [diff,freeU],freeV,map_nd r.nd r.uniq⟩
    have sub : u :: v :: es.map child ⊆ vs := by
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | rfl | h
      · exact hu
      · exact hv
      · exact r.subset h
    exact small (by simpa using nd.length_le_of_subset sub)
  subst v
  exact xu.trans (yv.reverse (by rintro _ _ ⟨e,he,k⟩; exact ⟨e,he,k.symm⟩))

theorem connected (tight : es.length + 1 = vs.length) : Connected M vs es :=
  Classical.byContradiction (fun bad => by have := r.disconnected bad; omega)

theorem forest : Forest M es := by
  intro e he walk
  let rest := es.filter (fun j => j != e)
  have convert : ∀ {a b}, Hinge.adj (first M) (second M) rest a b →
      Acyclic.adj child parent rest a b := by
    rintro a b ⟨j,hj,dir⟩
    refine ⟨j,hj,?_⟩
    rcases r.sides j (List.mem_filter.mp hj).1 with ⟨l,t⟩ | ⟨l,t⟩
    · rw [l,t]; exact dir
    · rw [l,t]; exact dir.symm.imp (fun h => h.symm) (fun h => h.symm)
  have path : Reach (Acyclic.adj child parent rest) (first M e) (second M e) :=
    Reach.lift id (fun edge => .single (convert edge)) walk
  apply Acyclic.forest rank child parent es r.order r.uniq e he
  rcases r.sides e he with ⟨l,t⟩ | ⟨l,t⟩
  · rw [l,t]; exact path
  · rw [l,t]
    exact path.reverse (by rintro _ _ ⟨j,hj,k⟩; exact ⟨j,hj,k.symm⟩)

end Ranked
end Bridge.Regions

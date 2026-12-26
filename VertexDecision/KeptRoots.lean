import VertexDecision.KeptBuild

noncomputable section
namespace VertexDecision.Branches.Stock
open Flare Cap Cap.Links DiskSection
open scoped Classical

variable {D E F : Type} {m : Stock D E} {u : End E} {P : V3} {L ε : ℝ}

variable {X : End E → V3}

theorem entry.add_kept [Fintype D] [Finite F] (a : m.away u)
    (sockets : m.SocketAt X) (e : m.entry u (X u) L ε)
    (s : F → V3 → Prop) (f : F) {b : ℕ} {w : D → V3} (plan : m.Schedule b w) :
    ∃ (g : Family) (inc : F → g.I), m.Extension u (X u) L ε s f g inc w ∧
      ∀ d : Development s, Backed d f (X u) L ε →
        ∃ k : Development g.shape, Extended d k inc ∧
          Kept k (s f) (m.side (m.G.port u) (m.slot u)) (X u) ∧ m.RegionLinks X w u k := by
  let P := X u
  let _ := Fintype.ofFinite F
  obtain ⟨p,h,live,bound⟩ := plan.build_kept sockets u a
  let _ : ∀ i, Fintype (p i).Face := fun i => (p i).finite
  obtain ⟨side,_,_,panel⟩ := e
  let W := w (m.G.port u)
  let g : Family := ⟨Option (Option F) ⊕ (Σ i, Option (p i).Face),inferInstance,
    diskShape (addFace s P (m.A (m.G.port u) (m.slot u)) (m.C (m.G.port u) (m.slot u)))
      (fun i => (p i).shape) (m.A (m.G.port u) (m.slot u)) (m.C (m.G.port u) (m.slot u))
      (fun i => (p i).A) (fun i => (p i).C) W⟩
  have ext := h.extend_at g.owns (plan.allowed _)
    ⟨.inl (some none),side⟩ ⟨.inl none,rfl⟩ (fun i => ⟨.inr ⟨i,none⟩,rfl⟩)
    (fun i _ ⟨j,eq⟩ => ⟨.inr ⟨i,some j⟩,eq⟩)
  choose d ready links using fun i => (live i).placed
  have use := h.mount_kept (shape := s) (f := f) plan a bound panel rfl rfl side d ready links
  refine ⟨g,fun x => .inl (some (some x)),⟨ext,fun _ => rfl,?_,?_⟩,use⟩
  · change Nat.card (Option (Option F) ⊕ (Σ i, Option (p i).Face)) + 1 ≤ _
    simp only [Nat.card_sum,Finite.card_option,Nat.card_sigma,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have low := h.weight
    unfold Pack.size at low
    omega
  · intro z back
    obtain ⟨k,b,_⟩ := use z back
    exact ⟨k,b⟩

theorem roots_kept [Fintype D] [Finite F] (sockets : m.SocketAt X)
    (left : m.entry (m.s,false) (X (m.s,false)) L ε)
    (right : m.entry (m.s,true) (X (m.s,true)) L ε)
    (s : F → V3 → Prop) (f g : F) {b : ℕ} {W : D → V3} (plan : m.Schedule b W) :
    ∃ (a : Family), m.Full s a W ∧
      ∀ d : Development s, Both d f g (X (m.s,false)) (X (m.s,true)) L ε →
        ∃ v : Development a.shape, v.connected ∧ Carries d v ∧
          Kept v (s f) (m.side (m.G.left m.s) (m.slot (m.s,false))) (X (m.s,false)) ∧
          Kept v (s g) (m.side (m.G.right m.s) (m.slot (m.s,true))) (X (m.s,true)) ∧
          (∀ z, m.Around W v z) ∧ ∀ e, e ≠ m.s → m.WallEnds X v e := by
  obtain ⟨r,j,hr,kr⟩ := left.add_kept (m.toDock.root false) sockets s f plan
  let _ := r.finite
  obtain ⟨t,k,ht,kt⟩ := right.add_kept (m.toDock.root true) sockets r.shape (j g) plan
  let A := m.G.region (m.s,false)
  let B := m.G.region (m.s,true)
  have split (x : D) : x ∈ A ↔ x ∉ B := m.G.branches m.tree m.s x
  have lift (q : V3 → Prop) (h : r.owns q) : t.owns q := by
    obtain ⟨i,a⟩ := h
    exact ⟨k i,(ht.old i).trans a⟩
  have count : A.ncard + B.ncard = Nat.card D := by
    have dis : Disjoint A B := Set.disjoint_left.mpr (fun x h => (split x).mp h)
    have all : A ∪ B = Set.univ := Set.eq_univ_of_forall (fun x =>
      (em (x ∈ B)).symm.imp (split x).mpr id)
    rw [← Set.ncard_union_eq dis,all,Set.ncard_univ]
  refine ⟨t,⟨plan.allowed,?_,?_,?_,?_⟩,?_⟩
  · intro x i
    by_cases h : x ∈ A
    · exact (hr.extent.panels x h i).imp (lift _) (lift _)
    · have b : x ∈ B := Classical.byContradiction (fun a => h ((split x).mpr a))
      exact ht.extent.panels x b i
  · intro e ne
    by_cases h : m.G.left e ∈ B
    · exact ht.extent.walls e ne h
    · exact lift _ (hr.extent.walls e ne ((split _).mpr h))
  · exact fun i => lift _ ⟨j i,hr.old i⟩
  · rw [← count]
    have p : Nat.card r.I + 1 ≤ Nat.card F + 57*A.ncard := hr.size
    have q : Nat.card t.I + 1 ≤ Nat.card r.I + 57*B.ncard := ht.size
    omega
  · intro d pair
    obtain ⟨d',e,near,a⟩ := kr d pair.first
    obtain ⟨d'',z,far,b⟩ := kt _ (pair.across e)
    have carry : Carries d' d'' :=
      (half.carries (d.place g (X (m.s,true))) d').trans z.carries
    rw [hr.old] at far
    refine ⟨d'',z.connected,e.carries.trans carry,carry near,far,?_,?_⟩
    · intro x
      by_cases h : x ∈ B
      · exact b.disk x h
      exact (a.disk x ((split x).mpr h)).lift carry
    intro x ne
    by_cases h : m.G.left x ∈ B
    · exact b.wall x ne h
    exact (a.wall x ne ((split _).mpr h)).lift carry

end VertexDecision.Branches.Stock

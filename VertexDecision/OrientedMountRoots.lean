import VertexDecision.OrientedMountFan

noncomputable section
namespace VertexDecision.Branches.Stock
open Flare Cap Cap.Links DiskSection
open scoped Classical

variable {D E F : Type} {m : Stock D E} {u : End E} {P : V3} {L ε : ℝ}

variable {X : End E → V3} {T : FaceRule}

theorem entry.add_oriented [Fintype D] [Finite F] (a : m.away u)
    (sockets : m.SocketAt X) (e : m.entry u (X u) L ε)
    (s : F → V3 → Prop) (f : F) {b : ℕ} {w : D → V3} (plan : m.Schedule b w) (rule : m.FitsRule w T) :
    ∃ (g : Family) (inc : F → g.I), m.Extension u (X u) L ε s f g inc w ∧
      ∀ d : Development s, Backed d f (X u) L ε →
        ∃ k : Development g.shape, Extended d k inc ∧
          Kept k (s f) (m.side (m.G.port u) (m.slot u)) (X u) ∧ m.RegionLinks X w u k ∧
          (Follows T d → Follows T k) := by
  let P := X u
  let _ := Fintype.ofFinite F
  obtain ⟨p,h,live,bound⟩ := plan.build_oriented sockets rule u a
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
  choose d ready ok links using fun i => (live i).placed
  have use := h.mount_oriented (shape := s) (f := f) plan a bound panel rfl rfl side d ready links
    (rule := rule) (children := ok)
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

theorem roots_oriented [Fintype D] [Finite F] (sockets : m.SocketAt X)
    (left : m.entry (m.s,false) (X (m.s,false)) L ε)
    (right : m.entry (m.s,true) (X (m.s,true)) L ε)
    (s : F → V3 → Prop) (f g : F) {b : ℕ} {W : D → V3} (plan : m.Schedule b W) (rule : m.FitsRule W T) :
    ∃ (a : Family), m.Full s a W ∧
      ∀ d : Development s, Both d f g (X (m.s,false)) (X (m.s,true)) L ε →
        ∃ v : Development a.shape, v.connected ∧ Carries d v ∧ (Follows T d → Follows T v) ∧
          Kept v (s f) (m.side (m.G.left m.s) (m.slot (m.s,false))) (X (m.s,false)) ∧
          Kept v (s g) (m.side (m.G.right m.s) (m.slot (m.s,true))) (X (m.s,true)) ∧
          (∀ z, m.Around W v z) ∧ ∀ e, e ≠ m.s → m.WallEnds X v e := by
  obtain ⟨r,j,hr,kr⟩ := left.add_oriented (m.toDock.root false) sockets s f plan rule
  let _ := r.finite
  obtain ⟨t,k,ht,kt⟩ := right.add_oriented (m.toDock.root true) sockets r.shape (j g) plan rule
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
    obtain ⟨d',e,near,a,inner⟩ := kr d pair.first
    obtain ⟨d'',z,far,b,outer⟩ := kt _ (pair.across e)
    have carry : Carries d' d'' :=
      (half.carries (d.place g (X (m.s,true))) d').trans z.carries
    rw [hr.old] at far
    refine ⟨d'',z.connected,e.carries.trans carry,fun h => outer ((inner h).rotate half _),carry near,far,?_,?_⟩
    · intro x
      by_cases h : x ∈ B
      · exact b.disk x h
      exact (a.disk x ((split x).mpr h)).lift carry
    intro x ne
    by_cases h : m.G.left x ∈ B
    · exact b.wall x ne h
    exact (a.wall x ne ((split _).mpr h)).lift carry

end VertexDecision.Branches.Stock

namespace VertexDecision.Branches
open Flare Relation Cap DiskSection
open scoped Classical
variable {T : FaceRule}

theorem transfer_oriented {A B : Type} {f : A → V3 → Prop} {g : B → V3 → Prop}
    (e : A ≃ B) (eq : ∀ a, g (e a) = f a) (d : Development g) (h : d.connected) (ok : Follows T d) :
    ∃ c : Development f, c.connected ∧ Carries d c ∧ Follows T c := by
  have j : ∀ a b, d.retained (e a) (e b) →
      ∃ p, f a p ∧ f b p ∧ d.place (e a) p = d.place (e b) p := by
    intro a b t
    rw [← eq a,← eq b]
    exact d.contact _ _ t
  refine ⟨⟨d.place ∘ e,?_,?_,fun a b => d.retained (e a) (e b),j⟩,?_,?_,?_⟩
  · intro a x y
    rw [← eq a]
    exact d.rigid _ _ _
  · intro a b ne
    rw [← eq a,← eq b]
    exact d.apart _ _ (e.injective.ne ne)
  · intro a b
    change ReflTransGen (fun a b => d.retained (e a) (e b)) a b
    have path := ReflTransGen.lift (p := fun a b => d.retained (e a) (e b))
      e.symm (fun x y t => by simpa [Function.onFun] using t) _ _ (h (e a) (e b))
    simpa [Function.onFun] using path

  · apply Carries.of_map e.symm id
    · intro i
      rw [← eq,e.apply_symm_apply]
    intro i x
    change d.place (e (e.symm i)) x = d.place i x
    rw [e.apply_symm_apply]
  · intro i
    change T.allow (f i) (d.place (e i))
    rw [← eq i]
    exact ok _

theorem Family.transfer_oriented {A : Type} [Finite A] {f : A → V3 → Prop} {g : Family}
    (sizes : Nat.card g.I ≤ Nat.card A) (inj : Function.Injective f)
    (cover : ∀ a, g.owns (f a)) (d : Development g.shape) (h : d.connected) (ok : Follows T d) :
    ∃ c : Development f, c.connected ∧ Carries d c ∧ Follows T c := by
  choose e labels using cover
  have one : Function.Injective e := by
    intro a b t
    apply inj
    rw [← labels a,← labels b,t]
  let _ := g.finite
  have onto := one.bijective_of_nat_card_le sizes
  exact Branches.transfer_oriented (Equiv.ofBijective e onto) labels d h ok


namespace Stock
variable {D E U : Type} {m : Stock D E}

theorem Full.transfer_oriented [Fintype D] [Fintype E] [Fintype U]
    {w : Shell.Core U E → V3 → Prop} {a : Family} {W : D → V3}
    (h : m.Full (initial w m.s) a W) (count : Fintype.card E + 1 = Fintype.card D)
    (walls : ∀ e, e ≠ m.s → m.wall e = w (Shell.filler e))
    (inj : Function.Injective (m.result w W)) (dev : Development a.shape) (conn : dev.connected)
    (ok : Follows T dev) :
    ∃ d : Development (m.result w W), d.connected ∧ Carries dev d ∧ Follows T d := by
  apply Family.transfer_oriented _ inj _ dev conn ok
  · have sizes := h.2.2.2.2
    rw [Nat.card_eq_fintype_card (α := Start U),Nat.card_eq_fintype_card (α := D)] at sizes
    simp only [Start,Fintype.card_sum,Fintype.card_bool] at sizes
    rw [Nat.card_eq_fintype_card (α := Shell.All U E D DiskMap.Panel)]
    simp only [Shell.All,Face,Shell.Core,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
      DiskMap.count.1]
    omega
  · rintro ((u|(_|e))|⟨d,j,i⟩)
    · exact h.2.2.2.1 (.inl u)
    · exact h.2.2.2.1 (.inr false)
    · by_cases t : e = m.s
      · subst e
        exact h.2.2.2.1 (.inr true)
      · change a.owns (w (Shell.filler e))
        rw [← walls e t]
        exact h.2.2.1 e t
    · cases j
      · exact (h.2.1 d i).1
      · exact (h.2.1 d i).2

end Stock
end VertexDecision.Branches

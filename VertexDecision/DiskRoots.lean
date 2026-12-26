import VertexDecision.DiskStock

noncomputable section
namespace VertexDecision.Branches
open Flare Cap Cap.Links DiskSection
open scoped Classical

structure Family where
  I : Type
  finite : Finite I
  shape : I → V3 → Prop

def Family.owns (g : Family) (f : V3 → Prop) := ∃ x, g.shape x = f
def Family.develops (g : Family) := ∃ d : Development g.shape, d.connected

namespace Stock

variable {D E F : Type} {m : Stock D E} {u : End E} {P : V3} {L ε : ℝ}

def entry (m : Stock D E) (u : End E) (P : V3) (L ε : ℝ) :=
  let x := m.G.port u
  let i := m.slot u
  triangle P (m.A x i) (m.C x i) = m.side x i ∧
    ∃ a c, FlatPanel P (m.A x i) (m.C x i) L ε a c

structure Extension (m : Stock D E) (u : End E) (P : V3) (L ε : ℝ)
    (s : F → V3 → Prop) (f : F) (g : Family) (inc : F → g.I) (W : D → V3) : Prop where
  extent : m.Extent u g.owns W
  old : ∀ i, g.shape (inc i) = s i
  size : Nat.card g.I + 1 ≤ Nat.card F + 57*(m.G.region u).ncard
  mount : ∀ d : Development s, Backed d f P L ε →
    ∃ k : Development g.shape, Extended d k inc

theorem entry.add [Fintype D] [Finite F] (a : m.away u) (e : m.entry u P L ε)
    (s : F → V3 → Prop) (f : F) :
    ∃ (g : Family) (inc : F → g.I) (W : D → V3), m.Extension u P L ε s f g inc W := by
  let _ := Fintype.ofFinite F
  obtain ⟨p,w,h⟩ := m.build u a
  let _ : ∀ i, Fintype (p i).Face := fun i => (p i).finite
  choose k ready using h.develops
  choose width wp size using fun i => face_bounds (p i).corners
  obtain ⟨side,a,c,panel⟩ := e
  let t := m.tip (m.G.port u)
  have mount := mount_side (shape := s) (f := f) (by decide : 0 < 27) t.O
    (fun i => (p i).A) (fun i => (p i).C) (fun i => (p i).outgoing)
    width wp size panel
  obtain ⟨W,allow,use⟩ := t.choose mount
  let g : Family := ⟨Option (Option F) ⊕ (Σ i, Option (p i).Face),inferInstance,
    diskShape (addFace s P (m.A (m.G.port u) (m.slot u)) (m.C (m.G.port u) (m.slot u)))
      (fun i => (p i).shape) (m.A (m.G.port u) (m.slot u)) (m.C (m.G.port u) (m.slot u))
      (fun i => (p i).A) (fun i => (p i).C) W⟩
  have ext := h.extend g.owns allow
    ⟨.inl (some none),side⟩ ⟨.inl none,rfl⟩ (fun i => ⟨.inr ⟨i,none⟩,rfl⟩)
    (fun i _ ⟨j,eq⟩ => ⟨.inr ⟨i,some j⟩,eq⟩)
  obtain ⟨v,hv⟩ := ext
  refine ⟨g,fun x => .inl (some (some x)),v,hv,fun _ => rfl,?_,?_⟩
  · change Nat.card (Option (Option F) ⊕ (Σ i, Option (p i).Face)) + 1 ≤ _
    simp only [Nat.card_sum,Finite.card_option,Nat.card_sigma,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have low := h.weight
    unfold Pack.size at low
    omega
  · intro d back
    obtain ⟨d',ext',_⟩ := use d back k ready
    exact ⟨d',ext'⟩

def Full (m : Stock D E) (s : F → V3 → Prop) (g : Family) (W : D → V3) :=
  (∀ d, (m.tip d).allowed (W d)) ∧
  (∀ d i, g.owns (m.side d i) ∧ g.owns (m.crown d i (W d))) ∧
  (∀ e, e ≠ m.s → g.owns (m.wall e)) ∧ (∀ i, g.owns (s i)) ∧
  Nat.card g.I + 2 ≤ Nat.card F + 57*Nat.card D

theorem roots [Fintype D] [Finite F] {Q : V3}
    (left : m.entry (m.s,false) P L ε) (right : m.entry (m.s,true) Q L ε)
    (s : F → V3 → Prop) (f g : F) :
    ∃ (a : Family) (W : D → V3), m.Full s a W ∧
      ∀ d : Development s, Both d f g P Q L ε → a.develops := by
  obtain ⟨r,j,w,hr⟩ := left.add (m.toDock.root false) s f
  let _ := r.finite
  obtain ⟨t,k,v,ht⟩ := right.add (m.toDock.root true) r.shape (j g)
  let A := m.G.region (m.s,false)
  let B := m.G.region (m.s,true)
  let W (x : D) := if x ∈ A then w x else v x
  have split (x : D) : x ∈ A ↔ x ∉ B := m.G.branches m.tree m.s x
  have lift (q : V3 → Prop) (h : r.owns q) : t.owns q := by
    obtain ⟨i,a⟩ := h
    exact ⟨k i,(ht.old i).trans a⟩
  have count : A.ncard + B.ncard = Nat.card D := by
    have dis : Disjoint A B := Set.disjoint_left.mpr (fun x h => (split x).mp h)
    have all : A ∪ B = Set.univ := Set.eq_univ_of_forall (fun x =>
      (em (x ∈ B)).symm.imp (split x).mpr id)
    rw [← Set.ncard_union_eq dis,all,Set.ncard_univ]
  refine ⟨t,W,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro x
    by_cases h : x ∈ A
    · simpa [W,h] using hr.extent.tall x h
    · have b : x ∈ B := Classical.byContradiction (fun a => h ((split x).mpr a))
      simpa [W,h] using ht.extent.tall x b
  · intro x i
    by_cases h : x ∈ A
    · rw [show W x = w x by simp [W,h]]
      exact (hr.extent.panels x h i).imp (lift _) (lift _)
    · have b : x ∈ B := Classical.byContradiction (fun a => h ((split x).mpr a))
      rw [show W x = v x by simp [W,h]]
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
    obtain ⟨d',e⟩ := hr.mount d pair.first
    obtain ⟨d'',z⟩ := ht.mount _ (pair.across e)
    exact ⟨d'',z.connected⟩

end Stock
end VertexDecision.Branches

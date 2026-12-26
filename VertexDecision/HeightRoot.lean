import VertexDecision.HeightBuild
import VertexDecision.DiskKit

noncomputable section
namespace VertexDecision.Branches.Stock
open Flare Cap Cap.Links DiskSection
open scoped Classical

variable {D E F : Type} {m : Stock D E} {u : End E} {P : V3} {L ε : ℝ}

theorem entry.add_at [Fintype D] [Finite F] (a : m.away u) (e : m.entry u P L ε)
    (s : F → V3 → Prop) (f : F) {b : ℕ} {w : D → V3} (plan : m.Schedule b w) :
    ∃ (g : Family) (inc : F → g.I), m.Extension u P L ε s f g inc w := by
  let _ := Fintype.ofFinite F
  obtain ⟨p,h,bound⟩ := plan.build u a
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
  refine ⟨g,fun x => .inl (some (some x)),ext,fun _ => rfl,?_,?_⟩
  · change Nat.card (Option (Option F) ⊕ (Σ i, Option (p i).Face)) + 1 ≤ _
    simp only [Nat.card_sum,Finite.card_option,Nat.card_sigma,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have low := h.weight
    unfold Pack.size at low
    omega
  · exact h.mount plan a bound panel rfl rfl

theorem roots_at [Fintype D] [Finite F] {Q : V3}
    (left : m.entry (m.s,false) P L ε) (right : m.entry (m.s,true) Q L ε)
    (s : F → V3 → Prop) (f g : F) {b : ℕ} {W : D → V3} (plan : m.Schedule b W) :
    ∃ (a : Family), m.Full s a W ∧
      ∀ d : Development s, Both d f g P Q L ε → a.develops := by
  obtain ⟨r,j,hr⟩ := left.add_at (m.toDock.root false) s f plan
  let _ := r.finite
  obtain ⟨t,k,ht⟩ := right.add_at (m.toDock.root true) r.shape (j g) plan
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
    obtain ⟨d',e⟩ := hr.mount d pair.first
    obtain ⟨d'',z⟩ := ht.mount _ (pair.across e)
    exact ⟨d'',z.connected⟩

end VertexDecision.Branches.Stock

namespace VertexDecision.DiskSection
open Flare Cap Cap.Links DiskMap DiskArms
open Branches (triangle FlatPanel Filler Stock Dock FiniteFace)
open scoped Classical

variable {U D E : Type}

variable {G : Links D E} {s : E} {M q L t B : ℝ} {rank : D → ℝ} {b : Batch D}
    {K : Subfield ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3}

namespace Kit
variable {r : Seats G} (k : Kit M q t K walls rim rank b r s)

variable [Fintype U] [Fintype D] [Fintype E]
open Branches (Start initial Both points)
local notation "St" => initial walls s

include k in
theorem grow_at (count : Fintype.card E + 1 = Fintype.card D)
    (first : St (.inr false) (r.point rim (s,false)))
    (second : St (.inr true) (r.point rim (s,true))) {n : ℕ} {W : D → V3}
    (plan : k.stock.Schedule n W) :
    (∀ d, Over K (W d)) ∧
      ({b with W := W} : Batch D).Valid M q walls rim rank ∧
      (Function.Injective (({b with W := W} : Batch D).faces walls) →
        Supported s r walls rim t M →
        ∃ d : Development (({b with W := W} : Batch D).faces walls), d.connected) := by
  obtain ⟨a,full,run⟩ := Branches.Stock.roots_at (k.entry false) (k.entry true) St
    (.inr false) (.inr true) plan
  refine ⟨fun d => (full.1 d).2,⟨k.valid.space,k.valid.ready,k.valid.positive,
    fun d => (full.1 d).1⟩,?_⟩
  rintro inj ⟨d,conn,support,diam⟩
  obtain ⟨_,_,panel⟩ := (k.entry false).2
  obtain ⟨R,orient⟩ := Branches.orient_filler d conn first second support panel.positive diam
  rw [← k.shape W] at inj ⊢
  exact full.transfer count (fun _ _ => rfl) inj (run _ orient)

end Kit
end VertexDecision.DiskSection

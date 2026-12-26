import VertexDecision.DiskBridge

noncomputable section
namespace VertexDecision.DiskStrict
open Flare Branches

variable {p q a b : V2} {P S T : Set V2} {M t : ℝ}

def Foot (q a : V2) (M t : ℝ) :=
  |a.1-q.1| ≤ 7*M*t ∧ q.2+3*t/8 < a.2

theorem Foot.on_top {s : ℝ} (h : Foot q a M t)
    (mp : 0 < M) (tp : 0 < t) (small : |s| ≤ 1/(1000*M)) :
    dot2 (-s,-1) a < dot2 (-s,-1) q := by
  have u := mul_le_mul small h.1 (abs_nonneg _) (by positivity)
  rw [← abs_mul,show 1/(1000*M)*(7*M*t) = 7*t/1000 by field_simp] at u
  simp only [dot2]
  linarith only [(abs_le.mp u).1,h.2,tp]

theorem Bridge.first (z : Bridge S p q M)
    (atP : p ∈ P) (high : ∀ x ∈ P, Exposed (0,1) p x) : P ∩ S = {p} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨atP,z.start⟩)
  rintro x ⟨xp,xs⟩
  have a := high x xp
  simp only [Exposed,dot2,zero_mul,one_mul,zero_add] at a
  exact a.2 (a.1.antisymm (z.floor _ xs))

theorem Bridge.last (z : Bridge S p q M) (mp : 0 < M) (tp : 0 < t)
    (l : Foot q a M t) (r : Foot q b M t) : S ∩ Tri q a b = {q} := by
  obtain ⟨s,u,g⟩ := z.ceiling
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨z.finish,subset_convexHull ℝ _ (Set.mem_insert _ _)⟩)
  rintro x ⟨xs,xq⟩
  have k := extreme (l.on_top mp tp u) (r.on_top mp tp u) _ xq
  refine k.2 (k.1.antisymm ?_)
  have i := g _ xs
  simp only [dot2] at i ⊢
  linarith only [i]

theorem Bridge.attach (z : Bridge S p q M) (mp : 0 < M) (tp : 0 < t)
    (atP : p ∈ P) (high : ∀ x ∈ P, Exposed (0,1) p x)
    (l : Foot q a M t) (r : Foot q b M t)
    (short : ∀ x ∈ S, x.2 < q.2+3*t/8) (later : ∀ x ∈ T, q.2+3*t/8 ≤ x.2) :
    P ∩ S = {p} ∧ S ∩ Tri q a b = {q} ∧ Disjoint S T ∧ Disjoint P (Tri q a b ∪ T) := by
  refine ⟨z.first atP high,z.last mp tp l r,Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_⟩
  · exact fun x h k => (short x h).not_ge (later x k)
  have low : ∀ x ∈ Tri q a b, Exposed (0,-1) q x := by
    apply extreme <;> simp only [dot2] <;> linarith only [l.2,r.2,tp]
  intro x xp mem
  have d := high x xp
  simp only [Exposed,dot2,zero_mul,one_mul,zero_add] at d
  have e := z.floor q z.finish
  rcases mem with xq|xt
  · have k := low x xq
    simp only [Exposed,dot2,zero_mul,neg_mul,one_mul,zero_add] at k
    have j := d.2 (by linarith only [d.1,k.1,e])
    have v := k.2 (by linarith only [d.1,k.1,e])
    exact z.diff (j.symm.trans v)
  linarith only [d.1,e,later x xt,tp]

end VertexDecision.DiskStrict

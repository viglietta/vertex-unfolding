import VertexDecision.Monotone
import VertexDecision.Edges

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {n a b c d x y z : V2} {s t u r : ℝ} {xs : List V2}

theorem straight (pos : 0 < dot2 n a) (len : 0 < t) (eq : y-x = t • a) :
    Chain n a a x y [] := by
  have h : Wedge n a a (y-x) := by
    rw [eq]
    have p := mul_pos len pos
    simp [Wedge,dot2,det] at p ⊢
    repeat' apply And.intro
    all_goals linarith
  exact ⟨pos,pos,h,by simp,by simp [Along,h,StrictSide,corners]⟩

theorem Chain.turn (h : Chain n a b x y xs) :
    Chain (perp n) (perp a) (perp b) (Plate.turn x) (Plate.turn y) (xs.map Plate.turn) := by
  have diff (u v : V2) : Plate.turn v - Plate.turn u = perp (v-u) := by
    apply Prod.ext <;> simp [Plate.turn,perp]
  have dot (u : V2) : dot2 (perp n) (perp u) = dot2 n u := by simp [perp,dot2,add_comm]
  have rot (u v : V2) : det (perp u) (perp v) = det u v := by simp [perp,det]; ring
  have wedge (u : V2) (k : Wedge n a b u) : Wedge (perp n) (perp a) (perp b) (perp u) := by
    simpa only [Wedge,dot,rot] using k
  refine ⟨by rw [dot]; exact h.first,by rw [dot]; exact h.last,
    by rw [diff]; exact wedge _ h.span,?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    obtain ⟨u,v,w⟩ := h.middle z hz
    rw [diff,diff,rot]
    exact ⟨wedge _ u,wedge _ v,w⟩
  · rw [←List.map_singleton,←List.map_append]
    apply Along.map _ _ h.all
    rintro p q ⟨i,j⟩
    refine ⟨by rw [diff]; exact wedge _ i,?_⟩
    intro z hz
    have m : z ∈ (x :: y :: xs).map Plate.turn := by
      simpa only [List.map_cons,corners,Set.mem_ofPred_eq] using hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    rcases j _ hu with rfl|rfl|e
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (by rw [diff,diff,rot]; exact e))

def FlatDir (v : V2) := 0 < v.1 ∧ |v.2| ≤ v.1/100

private theorem lin (hr : |r| ≤ 1) (dx : 0 < y.1-x.1)
    (sl : y.2-x.2 = (y.1-x.1)*t) (tiny : |t| ≤ 1/100) :
    Chain (1,r) (1,t) (1,t) x y [] := by
  have pos : 0 < dot2 (1,r) (1,t) := by
    have h : |r*t| ≤ 1*(1/100) := by rw [abs_mul]; exact mul_le_mul hr tiny (abs_nonneg _) zero_le_one
    simp only [dot2]
    linarith [(abs_le.mp h).1]
  exact straight pos dx (Prod.ext (by simp) sl)

private theorem lt_det (h : s < t) : 0 < det (1,s) (1,t) := by simp [det,h]

theorem rear_chain (pos : 0 < s) (sm : s ≤ 1/10000) (hr : |r| ≤ 1) (label : Label) :
    ∃ a b, FlatDir a ∧ FlatDir b ∧
      Chain (1,r) a b (lead s label.owns) (short s) (rear s label).tail.dropLast := by
  obtain ⟨h,k,g,m,l,e,eq⟩ := grade_range pos sm
  have t : 0 < tau s := by unfold tau; positivity
  have u : tau s ≤ 1/100 := by unfold tau; nlinarith
  let t₀ := s-eta s/(1-tau s)
  have tiny : eta s/(1-tau s) < s := by
    rw [div_lt_iff₀ (by linarith : 0 < 1-tau s)]
    nlinarith
  have tl : 0 < t₀ := sub_pos.mpr tiny
  have tr : t₀ < s := sub_lt_self _ (div_pos l (by linarith))
  have flat (q : ℝ) (a : -(1/100) ≤ q) (b : q ≤ 1/100) : FlatDir (1,q) :=
    ⟨by norm_num,abs_le.mpr ⟨a,b⟩⟩
  have singleLeft : Chain (1,r) (1,-s) (1,-s) (untagged s) 0 [] := by
    apply lin hr
    · norm_num [untagged]
    · simp only [untagged,Prod.fst_zero,Prod.snd_zero]; ring
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  have singleRight : Chain (1,r) (1,s) (1,s) 0 (short s) [] := by
    apply lin hr <;> simp [short,abs_le]; constructor <;> linarith
  have i : Chain (1,r) (1,-grade s) (1,-grade s) (long s) (longBack s) [] := by
    apply lin hr
    · simp [longBack,long]; linarith
    · simp [longBack,long,grade,eq]; ring
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  have j : Chain (1,r) (1,-s) (1,-s) (longBack s) 0 [] := by
    apply lin hr
    · simp [longBack]; linarith
    · simp only [longBack,Prod.fst_zero,Prod.snd_zero]; ring
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  have v : Chain (1,r) (1,t₀) (1,t₀) 0 (shortBack s) [] := by
    apply lin hr
    · simp [shortBack]; linarith
    · simp [shortBack,t₀]
      have nz : 1-tau s ≠ 0 := by linarith
      rw [mul_sub,mul_div_cancel₀ _ nz]
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  have w : Chain (1,r) (1,grade s) (1,grade s) (shortBack s) (short s) [] := by
    apply lin hr
    · simp [shortBack,short,t]
    · simp [shortBack,short,grade,eq]; ring
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  have gs : s < grade s := by unfold grade; linarith
  have vw := v.join w (lt_det (tr.trans gs))
  cases label with
  | plain =>
    have d := flat (-s/9) (by linarith) (by linarith)
    refine ⟨_,_,d,d,?_⟩
    change Chain (1,r) _ _ (untagged s) (short s) []
    apply lin hr
    · norm_num [untagged,short]
    · simp [untagged,short]; ring
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  | exposed =>
    exact ⟨_,_,flat _ (by linarith) (by linarith),flat _ (by linarith) (by linarith),
      singleLeft.join singleRight (lt_det (by linarith))⟩
  | single =>
    exact ⟨_,_,flat _ (by linarith) (by linarith),flat _ (by linarith) (by linarith),
      singleLeft.join vw (lt_det (by linarith))⟩
  | double =>
    exact ⟨_,_,flat _ (by linarith) (by linarith),flat _ (by linarith) (by linarith),
      (i.join j (lt_det (by linarith))).join vw (lt_det (by linarith))⟩

end VertexDecision.Lock.Plate

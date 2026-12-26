import VertexDecision.LinearPivot

noncomputable section
namespace VertexDecision
open Linear
variable {I : Type} [Finite I]
set_option maxHeartbeats 500000

theorem linear1 (strict : I → Bool) {a b a' b' : I → ℝ} {s : Seeds} {n : ℕ}
    (ha : ∀ i, Twin s n (a i) (a' i))
    (hb : ∀ i, Twin s n (b i) (b' i))
    (h : Agrees s (6*(n+1))) :
    (∃ x : ℝ, ∀ l, if strict l then 0 < a l*x+b l else 0 ≤ a l*x+b l) →
    ∃ x : ℝ, ∀ l, if strict l then 0 < a' l*x+b' l else 0 ≤ a' l*x+b' l := by
  rintro ⟨x,ok⟩
  by_cases p : Nonempty I
  · have good (l) : demand (strict l) (a l*x+(b l)) := by
      simpa only [← add_assoc, demand] using ok l
    obtain ⟨i,j,t,e,u⟩ := project strict a (fun l => b l) p x good
    refine ⟨(-b' i/a' i + -b' j/a' j)/2+t,?_⟩
    intro l
    have w := paired ha hb i j e l
    change demand (strict l) (pivot a' i j t b' l)
    have z : demand (strict l) (pivot a i j t b l) := u l
    unfold demand at *
    by_cases r : strict l = true <;> simp only [r, ite_true] at z ⊢
    · exact (w.pos h (by omega)).mp z
    · exact ((Twin.zero 0).le w h (by omega)).mp z
  · exact ⟨0,fun l => (p ⟨l⟩).elim⟩

theorem linear2 (strict : I → Bool) {a b c a' b' c' : I → ℝ} {s : Seeds} {n : ℕ}
    (ha : ∀ i, Twin s n (a i) (a' i))
    (hb : ∀ i, Twin s n (b i) (b' i))
    (hc : ∀ i, Twin s n (c i) (c' i))
    (h : Agrees s (36*(n+1))) :
    (∃ x y : ℝ, ∀ l, if strict l then 0 < a l*x+b l*y+c l else 0 ≤ a l*x+b l*y+c l) →
    ∃ x y : ℝ, ∀ l, if strict l then 0 < a' l*x+b' l*y+c' l else 0 ≤ a' l*x+b' l*y+c' l := by
  rintro ⟨x,y,ok⟩
  by_cases p : Nonempty I
  · have good (l) : demand (strict l) (a l*x+(b l*y+c l)) := by
      simpa only [← add_assoc, demand] using ok l
    obtain ⟨i,j,t,e,u⟩ := project strict a (fun l => b l*y+c l) p x good
    simp only [expand, demand] at u
    have go := linear1 strict (paired ha hb i j (SmallRat.zero 0)) (paired ha hc i j e)
      (h.mono (by omega))
    obtain ⟨y,v⟩ := go ⟨y,fun l => by simpa only [add_assoc] using u l⟩
    let w (l : I) := b' l*y+c' l
    refine ⟨(-w i/a' i + -w j/a' j)/2+t,y,?_⟩
    intro l
    simp only [add_assoc]
    change demand (strict l) (pivot a' i j t w l)
    simpa only [w, add_assoc, expand, demand] using v l
  · exact ⟨0,0,fun l => (p ⟨l⟩).elim⟩

theorem linear3 (strict : I → Bool) {a b c d a' b' c' d' : I → ℝ} {s : Seeds} {n : ℕ}
    (ha : ∀ i, Twin s n (a i) (a' i))
    (hb : ∀ i, Twin s n (b i) (b' i))
    (hc : ∀ i, Twin s n (c i) (c' i))
    (hd : ∀ i, Twin s n (d i) (d' i))
    (h : Agrees s (1000*(n+1))) :
    (∃ x y z : ℝ, ∀ l, if strict l then 0 < a l*x+b l*y+c l*z+d l else 0 ≤ a l*x+b l*y+c l*z+d l) →
    ∃ x y z : ℝ, ∀ l, if strict l then 0 < a' l*x+b' l*y+c' l*z+d' l else 0 ≤ a' l*x+b' l*y+c' l*z+d' l := by
  rintro ⟨x,y,z,ok⟩
  by_cases p : Nonempty I
  · have good (l) : demand (strict l) (a l*x+(b l*y+c l*z+d l)) := by
      simpa only [← add_assoc, demand] using ok l
    obtain ⟨i,j,t,e,u⟩ := project strict a (fun l => b l*y+c l*z+d l) p x good
    simp only [add_assoc, expand, demand] at u
    have go := linear2 strict (paired ha hb i j (SmallRat.zero 0)) (paired ha hc i j (SmallRat.zero 0)) (paired ha hd i j e)
      (h.mono (by omega))
    obtain ⟨y,z,v⟩ := go ⟨y,z,fun l => by simpa only [add_assoc] using u l⟩
    let w (l : I) := b' l*y+(c' l*z+d' l)
    refine ⟨(-w i/a' i + -w j/a' j)/2+t,y,z,?_⟩
    intro l
    simp only [add_assoc]
    change demand (strict l) (pivot a' i j t w l)
    simpa only [w, add_assoc, expand, demand] using v l
  · exact ⟨0,0,0,fun l => (p ⟨l⟩).elim⟩

end VertexDecision

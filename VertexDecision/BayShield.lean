import VertexDecision.TagMask

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

theorem mask_regular {a : Pt} {k : RodKind} {p : V2} (h : Mask k a) (s : k ≠ .bar)
    (c : p=(2,0) ∨ p=(-2,0) ∨ p=(0,2) ∨ p=(0,-2))
    (far : 2 ≤ |(convertPt a).1-p.1| ∨ 2 ≤ |(convertPt a).2-p.2|)
    (box : Near (31/10+52/100) (convertPt a))
    (small : Near (23/10+52/100) (convertPt a-p)) : False := by
  simp only [Mask,s,ite_false] at h
  have k : |(convertPt a).1| = 3 ∧ (convertPt a).2=0 ∨
      (convertPt a).1=0 ∧ |(convertPt a).2|=3 := by
    rcases h with x|x|x
    · have w : 4 ≤ |(convertPt a).1| := by simp only [convertPt]; exact_mod_cast x
      linarith [box.1]
    · have w : 4 ≤ |(convertPt a).2| := by simp only [convertPt]; exact_mod_cast x
      linarith [box.2]
    · simp only [convertPt]; exact_mod_cast x
  rcases c with rfl|rfl|rfl|rfl <;>
    simp only [Near,Prod.fst_sub,Prod.snd_sub,abs_le,le_abs,abs_eq (by norm_num : (0:ℝ) ≤ 3)] at small k far
  all_goals rcases k with ⟨x|x,y⟩|⟨x,y|y⟩ <;> norm_num [x,y] at small <;> norm_num [x,y] at far

theorem mask_jaw {a : Pt} {p : V2} (h : Mask .bar a)
    (c : |p.1|=2 ∧ |p.2|=50)
    (far : 2 ≤ |(convertPt a).1-p.1| ∨ 2 ≤ |(convertPt a).2-p.2|)
    (x : |(convertPt a).1| ≤ 31/10+52/100)
    (y : |(convertPt a).2| ≤ 53+52/100)
    (small : Near (23/10+52/100) (convertPt a-p)) : False := by
  simp only [Mask,ite_true] at h
  have e : |(convertPt a).1|=3 ∧ |(convertPt a).2|=50 := by
    rcases h with i|i|i
    · have w : 4 ≤ |(convertPt a).1| := by simp only [convertPt]; exact_mod_cast i
      linarith
    · have w : 57 ≤ |(convertPt a).2| := by simp only [convertPt]; exact_mod_cast i
      linarith
    · simp only [convertPt]; exact_mod_cast i
  simp only [Near,Prod.fst_sub,Prod.snd_sub,abs_le,le_abs,abs_eq (by norm_num : (0:ℝ) ≤ 3),
    abs_eq (by norm_num : (0:ℝ) ≤ 2),abs_eq (by norm_num : (0:ℝ) ≤ 50)] at c small e far
  rcases far with l|l
  · rcases c.1 with i|i <;> rcases e.1 with j|j <;> norm_num [i,j] at small <;> norm_num [i,j] at l
  · rcases c.2 with i|i <;> rcases e.2 with j|j <;> norm_num [i,j] at small <;> norm_num [i,j] at l

theorem mask_long {a : Pt} (h : Mask .bar a)
    (x : |(convertPt a).1| ≤ 1+52/100)
    (y : |(convertPt a).2| ≤ 53+52/100) : False := by
  simp only [Mask,ite_true] at h
  rcases h with i|i|⟨i,_⟩
  · have w : 4 ≤ |(convertPt a).1| := by simp only [convertPt]; exact_mod_cast i
    linarith
  · have w : 57 ≤ |(convertPt a).2| := by simp only [convertPt]; exact_mod_cast i
    linarith
  · have w : |(convertPt a).1| = 3 := by simp only [convertPt]; exact_mod_cast i
    linarith

theorem mask_link {a : Pt} (h : Mask .hinge a) (x : Near (1+52/100) (convertPt a)) : False := by
  have k : 3 ≤ |(convertPt a).1| ∨ 3 ≤ |(convertPt a).2| := by
    simp only [convertPt]
    norm_cast
    simp [Mask,abs_eq_max_neg] at h ⊢
    omega
  rcases k with i|i
  · linarith [x.1]
  · linarith [x.2]

theorem cage {A B : Set V2} {o m : V2} {x y : ℝ} (bad : ¬ Apart A B)
    (beam : ∀ v ∈ A, Near (52/100) (v-(o+m)))
    (plate : ∀ v ∈ B, |v.1-o.1| ≤ x ∧ |v.2-o.2| ≤ y) :
    |m.1| ≤ x+52/100 ∧ |m.2| ≤ y+52/100 := by
  simp only [Near,abs_le,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at beam plate
  suffices h : ¬ (m.1 < -(x+52/100) ∨ x+52/100 < m.1 ∨
      m.2 < -(y+52/100) ∨ y+52/100 < m.2) by
    push Not at h
    exact ⟨abs_le.mpr ⟨h.1,h.2.1⟩,abs_le.mpr h.2.2⟩
  intro h
  apply bad
  rcases h with h|h|h|h
  · exact WestOf.side (h:=o.1-x) (fun v hv => by linarith [beam v hv]) (fun v hv => by linarith [plate v hv])
  · exact backward (WestOf.side (h:=o.1+x) (fun v hv => by linarith [plate v hv]) (fun v hv => by linarith [beam v hv]))
  · exact low.over (d:=o.2-y) (fun v hv => by linarith [beam v hv]) (fun v hv => by linarith [plate v hv])
  · exact backward (low.over (d:=o.2+y) (fun v hv => by linarith [plate v hv]) (fun v hv => by linarith [beam v hv]))

namespace Design
variable (D : Design Q s)

theorem pin_offset (use : z.used (n+3*m)) (a : Fin 8) (l : Bool) :
    Near (1/1000) (D.pos (Port.owns ⟨z,a,l⟩)-D.pos z.left) := by
  cases l
  · exact D.close use
  · change Near _ (D.pos z.left-D.pos z.left)
    norm_num [Near]

structure Intrusion (D : Design Q s) (u p : Main Q) (w : Pole) (c : Bool)
    (z : Slot) (a : Fin 8) (k : RodKind) : Prop where
  mask : Mask k (relPin Q u w z a)
  bad : ¬ Apart (D.screen u w c) (D.region p)
  beam : ∀ v ∈ D.screen u w c, Near (52/100) (v-(D.atPin z a+convertPt (relPin Q u w z a)))
  far : solid Q p →
    let t := convertPt (relPin Q u w z a)
    let h := localCenter Q p z a
    2 ≤ |t.1-h.1| ∨ 2 ≤ |t.2-h.2|

theorem local_intrusion {d : Device} (e : PartOf Q z a d p) (a' : Usable Q s u w c)
    (bad : ¬ Apart (D.screen u w c) (D.region p)) : Intrusion D u p w c z a d.kind := by
  obtain ⟨v,r,t⟩ := next_to a'.active
  have g : near 39 (pointOf Q u) (firstPort z a).base := by
    by_contra j
    apply bad
    apply zone_gap (D.screen_box u w c) (fun x hx => ((D.window e).1 x hx).1)
    intro close
    exact j (from_move (small_steps D.scale D.board) (home_used u)
      (Port.support (show (firstPort z a).Used _ from e.live.1))
      (located u) (Port.central e.live.1) (by norm_num)
      (by norm_num : ((2:ℝ)+70+5)/2 < ((39:ℤ):ℝ)) close)
  have ne : u ≠ p := by rintro rfl; exact bad (D.beside t a').1
  have nv : v ≠ p := by rintro rfl; exact bad (D.beside t a').2
  rcases u with x|⟨q,i⟩
  · exact (free x.2.property z a (g.mono (by decide))).elim
  obtain ⟨j,k⟩ := Port.bands (((twig_zone q i).flip.plus g).mono (by decide))
  change q.port.slot = z at j
  change q.port.num = a at k
  subst z a
  obtain rfl : q.dev=d := Option.some.inj (q.assigned.symm.trans e.live.2)
  refine ⟨mask_here t.holds,bad,?_,fun l => away_mid t _ _ l ne nv⟩
  intro x hx
  have near := (D.screen_region _ _ _).near hx
  rw [midpoint,←relPin_center Q _ _ q.port.slot q.port.num] at near
  have o : Near (1/1000) (D.pos (home Q (.inr ⟨q,i⟩))-D.pos q.port.slot.left) :=
    D.pin_offset q.use q.port.num q.port.left
  simp only [atPin,Near,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at o near ⊢
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end Design
end VertexDecision.Trace.Build

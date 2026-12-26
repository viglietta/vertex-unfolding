import VertexDecision.UniversalEncode

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build Lock Lock.Plate ETR RealSystem Relation
open scoped Classical

variable {F : Type} {D : Board F} {M : F → Motion} {l : ℕ}

def Board.adj (D : Board F) (i j : F) :=
  ∃ p ∈ D.pins, (p.src = i ∧ p.dst = j) ∨ (p.src = j ∧ p.dst = i)

theorem spread [Fintype F] {R : F → F → Prop} {root : F}
    (conn : ∀ i, ReflTransGen R root i) (f : F → ℝ)
    {B : ℝ} (pos : 0 ≤ B)
    (step : ∀ i j, R i j → |f j - f i| ≤ B) (i : F) :
    |f i - f root| ≤ (Fintype.card F : ℝ)*B := by
  let ball (n : ℕ) := Finset.univ.filter fun j => |f j - f root| ≤ (n:ℝ)*B
  have mem (n : ℕ) (j : F) : j ∈ ball n ↔ |f j - f root| ≤ (n:ℝ)*B := by simp [ball]
  by_contra! bad
  have miss {n : ℕ} (h : n ≤ Fintype.card F) : i ∉ ball n :=
    fun hi => bad.not_ge (((mem n i).mp hi).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h) pos))
  have grow (n : ℕ) (hn : n ≤ Fintype.card F) : ball n ⊂ ball (n+1) := by
    constructor
    · intro j hj
      rw [mem] at hj ⊢
      push_cast
      linarith
    intro rev
    apply miss hn
    have reach (j : F) (walk : ReflTransGen R root j) : j ∈ ball n := by
      induction walk with
      | refl => rw [mem,sub_self,abs_zero]; positivity
      | @tail a b _ edge ih =>
        apply rev
        rw [mem] at ih ⊢
        calc
          |f b - f root| ≤ |f b - f a| + |f a - f root| := abs_sub_le _ _ _
          _ ≤ B + (n:ℝ)*B := add_le_add (step a b edge) ih
          _ = _ := by push_cast; ring
    exact reach i (conn i)
  have size (n : ℕ) (hn : n ≤ Fintype.card F) : n < (ball n).card := by
    induction n with
    | zero => exact Finset.card_pos.mpr ⟨root,by simp [mem]⟩
    | succ n ih =>
      have a := ih (by omega)
      have b := Finset.card_lt_card (grow n (by omega))
      omega
  exact (size _ le_rfl).not_ge (Finset.card_le_univ _)

def recenter (M : F → Motion) (v : V2) (i : F) : Motion :=
  { M i with shift := (M i).shift - v }

theorem centered (M : F → Motion) (v : V2) (i : F) (p : V2) :
    (recenter M v i).go p = (M i).go p - v := by
  simp only [recenter,Motion.go,world]
  abel

theorem Board.layout.center (h : D.layout M) (v : V2) : D.layout (recenter M v) := by
  constructor
  · intro p hp
    rw [centered,centered,h.1 p hp]
  intro i j ne
  obtain ⟨n,u,w⟩ := (screen_iff _ _).mp (h.2 i j ne)
  apply (screen_iff _ _).mpr
  refine ⟨n,u,?_⟩
  have dot (x : V2) : dot2 n (x-v) = dot2 n x - dot2 n v := by simp [dot2]; ring
  simpa only [placed,Set.mem_ofPred_eq,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,
    centered,dot,sub_left_inj,sub_le_sub_iff_right] using w

theorem limit_component {p : XY} (h : Short l p) {a b : ℝ}
    (u : |a| ≤ 1) (v : |b| ≤ 1) :
    |(p.1:ℝ)*a + (p.2:ℝ)*b| ≤ 2*(2:ℝ)^l := by
  have t : |(p.1:ℝ)| ≤ (2:ℝ)^l := by exact_mod_cast h.1.le
  have w : |(p.2:ℝ)| ≤ (2:ℝ)^l := by exact_mod_cast h.2.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) u).trans t)
    ((mul_le_of_le_one_right (abs_nonneg _) v).trans w)

def part (b : Bool) (p : V2) := if b then p.2 else p.1

theorem part_step (b : Bool) (a : Motion) (p : XY) (h : Short l p) :
    |part b (a.go (realPt p)) - part b a.shift| ≤ 2*(2:ℝ)^l := by
  obtain ⟨u,v⟩ := unit_component a.basis.first
  obtain ⟨s,t⟩ := unit_component a.basis.second
  cases b
  · simpa [part,Motion.go,world,place,realPt] using limit_component h u s
  · simpa [part,Motion.go,world,place,realPt] using limit_component h v t

theorem Board.layout.shift_bound [Fintype F] (h : D.layout M) (small : D.Small l)
    {root : F} (conn : ∀ i, ReflTransGen D.adj root i) (b : Bool) (i : F) :
    |part b ((M i).shift - (M root).shift)| ≤ 2^(Fintype.card F + l + 2) := by
  have dist (p : Pin F) (hp : p ∈ D.pins) :
      |part b (M p.src).shift - part b (M p.dst).shift| ≤ 4*2^l := by
    have u := part_step b (M p.src) p.left (small.anchors p hp).1
    have v := part_step b (M p.dst) p.right (small.anchors p hp).2
    rw [h.1 p hp,abs_sub_comm] at u
    exact (abs_sub_le _ _ _).trans ((add_le_add u v).trans (by linarith))
  have t : part b ((M i).shift - (M root).shift) =
      part b (M i).shift - part b (M root).shift := by cases b <;> rfl
  rw [t]
  refine (spread conn (fun j => part b (M j).shift)
    (B:=4*2^l) (by positivity) ?_ i).trans ?_
  · rintro a d ⟨p,hp,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · rw [abs_sub_comm]; exact dist p hp
    exact dist p hp
  have g : (Fintype.card F:ℝ) ≤ 2^(Fintype.card F) := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=Fintype.card F)).le
  rw [pow_add,pow_add]
  nlinarith only [mul_le_mul_of_nonneg_right g (show (0:ℝ) ≤ 2^l by positivity)]

end VertexDecision.Universal

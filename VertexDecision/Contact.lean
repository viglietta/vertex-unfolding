import VertexDecision.TileNet

noncomputable section
namespace VertexDecision.Trace
open Flare Lock.Plate
open scoped Classical

variable {S : Set Pt} {p q : Pt} {x : V2} {s : ℝ}

theorem common_east {a b c d : Label} (e : InSquare (x-center p) a b c d)
    (f : Slide.Near 1 (x-center q)) (lt : (center p).1+2 ≤ (center q).1) :
    q = (p.1+1,p.2) ∧ AllowedMid b := by
  obtain ⟨hx,hy⟩ := f
  simp only [center,Prod.fst_sub,Prod.snd_sub,abs_le] at hx hy lt
  rcases e.2.1 with k|⟨k,h⟩
  · simp only [center,Prod.fst_sub] at k
    linarith
  simp only [center,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at k
  have u : (q.1:ℝ)=p.1+1 := by linarith
  have v : |(q.2:ℝ)-p.2| < 1 := by rw [abs_lt]; constructor <;> linarith
  have w : |q.2-p.2| < 1 := by exact_mod_cast v
  rw [abs_lt] at w
  exact ⟨Prod.ext (by exact_mod_cast u) (by omega),h⟩

theorem common_north {a b c d : Label} (e : InSquare (x-center p) a b c d)
    (f : Slide.Near 1 (x-center q)) (lt : (center p).2+2 ≤ (center q).2) :
    q = (p.1,p.2+1) ∧ AllowedMid c := by
  obtain ⟨hx,hy⟩ := f
  simp only [center,Prod.fst_sub,Prod.snd_sub,abs_le] at hx hy lt
  rcases e.2.2.1 with k|⟨k,h⟩
  · simp only [center,Prod.snd_sub] at k
    linarith
  simp only [center,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at k
  have u : (q.2:ℝ)=p.2+1 := by linarith
  have v : |(q.1:ℝ)-p.1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have w : |q.1-p.1| < 1 := by exact_mod_cast v
  rw [abs_lt] at w
  exact ⟨Prod.ext (by omega) (by exact_mod_cast u),h⟩

theorem Network.touch (A : Network S) (pos : 0 < s) (sm : s ≤ 1/10000)
    (diff : p ≠ q) (a : x ∈ A.shape s p) (b : x ∈ A.shape s q) : A.bond p q := by
  have l := tile_square pos sm a
  have r := tile_square pos sm b
  rcases distant diff with h|h|h|h
  · obtain ⟨z,k⟩ := common_east l r.near h
    rw [z]
    exact (A.mid _ _).mp k
  · obtain ⟨z,k⟩ := common_east r l.near h
    rw [z]
    exact A.symm _ _ ((A.mid _ _).mp k)
  · obtain ⟨z,k⟩ := common_north l r.near h
    rw [z]
    exact (A.mid _ _).mp k
  · obtain ⟨z,k⟩ := common_north r l.near h
    rw [z]
    exact A.symm _ _ ((A.mid _ _).mp k)

variable {J : Type} (G : Cap.Links S J)
  (mask_ok : ∀ p ∈ S, mask p.1 p.2)
  (adj : ∀ e, step (G.left e).val (G.right e).val)

def network (mask_ok : ∀ p ∈ S, mask p.1 p.2)
    (adj : ∀ e, step (G.left e).val (G.right e).val) : Network S where
  ok := mask_ok
  bond p q := ∃ x y : S, x.val = p ∧ y.val = q ∧ G.Adj x y
  at_site := by
    rintro _ _ ⟨x,y,rfl,rfl,f⟩
    refine ⟨x.property,y.property,?_⟩
    rcases f with ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact adj e
    · simpa only [step,abs_sub_comm] using adj e
  symm := by
    rintro _ _ ⟨x,y,rfl,rfl,e,h⟩
    exact ⟨y,x,rfl,rfl,e,h.symm⟩

theorem adj_iff (x y : S) : (network G mask_ok adj).bond x.val y.val ↔ G.Adj x y := by
  constructor
  · rintro ⟨a,b,e,f,h⟩
    rwa [← Subtype.ext e,← Subtype.ext f]
  · exact fun h => ⟨x,y,rfl,rfl,h⟩

end VertexDecision.Trace

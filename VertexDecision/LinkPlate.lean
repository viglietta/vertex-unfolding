import VertexDecision.Comparator

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare
open VertexDecision.Slide (Near Axes)

variable {p q u v a b z : V2} {s h d : ℝ} {A B : Set V2} {f g : V2 → V2}

def footpath (v : V2) := place v (perp v)
def path (p b : V2) (x : V2) := p + footpath (b-p) x

def marked (s h : ℝ) (p b : V2) (f : V2 → V2) :=
  f 0 = p ∧ f E = b ∧
    ∀ x ∈ outline (link h), ∀ y ∈ outline (link h), sq2 (f x-f y) = 2*s^4*sq2 (x-y)

theorem marked.length (points : marked s h p b f) : sq2 (p-b) = 2*s^4 := by
  have foo := points.2.2 0 (by simp [outline,corners]) E (by simp [outline,corners,link])
  rw [points.1,points.2.1] at foo
  simpa [E,sq2,dot2] using foo

theorem path.marked (h : ℝ) (length : sq2 (b-p) = 2*s^4) : marked s h p b (path p b) := by
  refine ⟨by simp [path,footpath,place],by simp [path,footpath,place,E],?_⟩
  intro x _ y _
  simp only [path,add_sub_add_left_eq_sub,←length]
  simp [footpath,place,sq2,dot2,perp]
  ring

set_option maxHeartbeats 2000000 in
theorem link_direction (hd : 0 < d) (x : |v.1-d| ≤ d/10) (y : |(|v.2|)-d| ≤ d/10)
    (small : |h| ≤ 1/10) (corner : z ∈ outline (link h)) :
    |(footpath v z).1| ≤ 2*d ∧
    (0 ≤ (footpath v z).2 ∧ (footpath v z).2 ≤ v.2 ∨
      v.2 ≤ (footpath v z).2 ∧ (footpath v z).2 ≤ 0) := by
  obtain ⟨xl,xr⟩ := abs_le.mp x
  obtain ⟨yl,yr⟩ := abs_le.mp y
  have x1 : |h*v.1| ≤ 11/100*d := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < v.1)]
    nlinarith
  have y1 : |h*v.2| ≤ 11/100*d := by
    rw [abs_mul]
    nlinarith [abs_nonneg v.2]
  obtain ⟨l,r⟩ := abs_le.mp x1
  obtain ⟨l',r'⟩ := abs_le.mp y1
  simp only [outline,corners,Set.mem_ofPred_eq,link,List.mem_cons,List.not_mem_nil,or_false] at corner
  rcases le_total v.2 0 with neg|pos
  · rw [abs_of_nonpos neg] at yl yr
    apply (fun h : _ ∧ _ => And.intro h.1 (Or.inr h.2))
    rcases corner with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [footpath,place,perp,next,E,lower,upper,Prod.fst_add,Prod.snd_add,
        Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        Prod.fst_zero,Prod.snd_zero,abs_le] <;>
      repeat' apply And.intro
    all_goals linarith only [hd,xl,xr,yl,yr,l,r,l',r']
  · rw [abs_of_nonneg pos] at yl yr
    apply (fun h : _ ∧ _ => And.intro h.1 (Or.inl h.2))
    rcases corner with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [footpath,place,perp,next,E,lower,upper,Prod.fst_add,Prod.snd_add,
        Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        Prod.fst_zero,Prod.snd_zero,abs_le] <;>
      repeat' apply And.intro
    all_goals linarith only [hd,xl,xr,yl,yr,l,r,l',r']

def high (A : Set V2) (t : ℝ) := ∀ z ∈ A, t ≤ z.2
def low (A : Set V2) (t : ℝ) := ∀ z ∈ A, z.2 ≤ t
def belt (A : Set V2) (t : ℝ) := ∀ z ∈ A, |z.1| ≤ t

theorem low.over (l : low A d) (u : high B d) : Apart A B :=
  .inr (.inr ⟨N,d,by simp [N],fun z pt => by simpa [N,dot2] using l z pt,
    fun z pt => by simpa [N,dot2] using u z pt⟩)

theorem high.ext {w : ℝ} (u : high A d) (sm : w ≤ d) : high A w := fun z hz => sm.trans (u z hz)
theorem low.ext {w : ℝ} (u : low A d) (sm : d ≤ w) : low A w := fun z hz => (u z hz).trans sm

def placed (p b : V2) (h : ℝ) := path p b '' outline (link h)

theorem link_layout (hd : 0 < d) (small : |h| ≤ 1/10)
    (x : |p.1| ≤ d/100) (y : |p.2+2*d| ≤ d/100)
    (i : |b.1-d| ≤ d/25) (j : |b.2+d| ≤ d/25) :
    p.2 < b.2 ∧ b.2 < 0 ∧ belt (placed 0 b h) (3*d) ∧ belt (placed p b h) (3*d) ∧
    low (placed 0 b h) 0 ∧ high (placed 0 b h) b.2 ∧
    low (placed p b h) b.2 ∧ high (placed p b h) p.2 := by
  obtain ⟨xl,xr⟩ := abs_le.mp x
  obtain ⟨yl,yr⟩ := abs_le.mp y
  obtain ⟨il,ir⟩ := abs_le.mp i
  obtain ⟨jl,jr⟩ := abs_le.mp j
  have pb : p.2 < b.2 := by linarith
  have neg : b.2 < 0 := by linarith
  have ax : |b.1-d| ≤ d/10 := by linarith
  have ay : |(|b.2|)-d| ≤ d/10 := by
    rw [abs_of_neg neg,abs_le]; constructor <;> linarith
  have bx : |(b-p).1-d| ≤ d/10 := by
    rw [Prod.fst_sub,abs_le]; constructor <;> linarith
  have by' : |(|(b-p).2|)-d| ≤ d/10 := by
    rw [Prod.snd_sub,abs_of_pos (sub_pos.mpr pb),abs_le]; constructor <;> linarith
  have top (z : V2) (hz : z ∈ placed 0 b h) : |z.1| ≤ 3*d ∧ b.2 ≤ z.2 ∧ z.2 ≤ 0 := by
    obtain ⟨a,ha,rfl⟩ := hz
    obtain ⟨w,e⟩ := link_direction hd ax ay small ha
    simp only [path,zero_add,sub_zero]
    exact ⟨by linarith,e.resolve_left (by rintro ⟨c,d⟩; linarith)⟩
  have bot (z : V2) (hz : z ∈ placed p b h) : |z.1| ≤ 3*d ∧ p.2 ≤ z.2 ∧ z.2 ≤ b.2 := by
    obtain ⟨a,ha,rfl⟩ := hz
    obtain ⟨w,e⟩ := link_direction hd bx by' small ha
    simp only [Prod.snd_sub] at e
    obtain ⟨u,v⟩ := e.resolve_right (by rintro ⟨c,d⟩; linarith)
    simp only [path,Prod.snd_add,Prod.fst_add]
    exact ⟨by linarith [abs_add_le p.1 (footpath (b-p) a).1],by linarith,by linarith⟩
  exact ⟨pb,neg,fun z t => (top z t).1,fun z t => (bot z t).1,
    fun z t => (top z t).2.2,fun z t => (top z t).2.1,
    fun z t => (bot z t).2.2,fun z t => (bot z t).2.1⟩

end VertexDecision.Lock.Plate

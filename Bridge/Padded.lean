import Bridge.Plan
import Bridge.LoadLimits
import Bridge.Dimension

namespace Bridge.Padded
open SingleCut Plan
noncomputable section
variable {ι : Type} (d : Problem ι)

def groupCount := d.labels.length + (Slots.items d.cnf).length
def items := 3*d.labels.length + (Slots.items d.cnf).length
def n0 := 2 + items d + (groupCount d + 1)
def count := Dimension.N d.B (n0 d)
def s := count d - (2 + items d)
def σ := Dimension.scale d.B (n0 d)
def B := σ d * d.B
def h := B d / 2
def A := σ d * d.U - h d

abbrev Point := Vertex ι (Slots.Item d.cnf) (s d)
abbrev Labels (m : Nat) := Table ι (Slots.Item d.cnf) (s d) m

theorem sizes : groupCount d + 1 ≤ s d ∧
    2 + s d + items d = count d ∧ count d < σ d := by
  obtain ⟨limit,strict,_⟩ := Dimension.ample d.B (n0 d)
  change n0 d ≤ count d at limit
  unfold n0 at limit
  exact ⟨by unfold s; omega, by unfold s; omega, strict⟩

theorem enough : d.labels.length + 1 ≤ count d := by
  have eq := (sizes d).2.1
  unfold items at eq
  omega

theorem scale_pos : 0 < σ d := Nat.zero_lt_of_lt (sizes d).2.2

theorem width : B d = 2*h d :=
  (LoadScale.half_width (Dimension.D d.B (n0 d)) d.B (by rw [Dimension.D_eq]; omega)).symm

theorem B_pos : 0 < B d := Nat.mul_pos (scale_pos d) (by unfold Problem.B; omega)

theorem range (two : 2 ≤ d.labels.length) : h d ≤ σ d * d.U ∧ A d ≤ count d * B d := by
  obtain ⟨lo,hi⟩ := LoadLimits.range d two
  have e : B d ≤ σ d * d.U := Nat.mul_le_mul_left _ lo
  have m := Nat.mul_le_mul_left (σ d) hi
  rw [Nat.mul_left_comm (σ d)] at m
  have hi' := Nat.le_trans m (Nat.mul_le_mul_right (B d) (enough d))
  unfold A
  have := width d
  omega

def pads : List (Point d) := (List.finRange (s d)).map Vertex.spacer
def fixed : List (Point d) := .first :: .last :: pads d
def rest : List (Point d) :=
  pads d ++ Inventory.items d.hardware Vertex.P Vertex.Q Vertex.ordinary ++ d.labels.map Vertex.Y

def cost (a b : Nat) : Point d → Nat
  | .left | .right => 0
  | .first => a
  | .last => b
  | .spacer _ => 2 * B d
  | .P _ => B d
  | .Q l => σ d * (d.B - d.weight l)
  | .Y _ => 1
  | .ordinary j => σ d * Slots.weight j

def M := ((rest d).map (cost d 0 0)).sum
def T := LoadScale.T (M d) (A d) (h d)
def first := LoadScale.first (M d) (A d) (h d)
def last := LoadScale.last (M d) (A d) (h d)
def w := cost d (first d) (last d)

theorem rest_length : 2 + (rest d).length = count d := by
  have eq := (sizes d).2.1
  unfold items at eq
  simp only [rest,pads,Inventory.items,List.length_append,List.length_map,List.length_finRange]
  change 2 + (s d + (d.labels.length + d.labels.length + (Slots.items d.cnf).length) +
      d.labels.length) = count d
  omega

theorem rest_vertices (x : Point d) (hx : x ∈ rest d) :
    (x ≠ .left ∧ x ≠ .right ∧ x ≠ .first ∧ x ≠ .last) := by
  simp only [rest,pads,Inventory.items,List.mem_append,List.mem_map] at hx
  rcases hx with ((⟨_,_,rfl⟩|((⟨_,_,rfl⟩|⟨_,_,rfl⟩)|⟨_,_,rfl⟩))|⟨_,_,rfl⟩)
  all_goals simp

theorem rest_cost (x : Point d) (hx : x ∈ rest d) :
    w d x = cost d 0 0 x ∧ 0 < w d x ∧ w d x ≤ 2*B d := by
  obtain ⟨p,q,r,z⟩ := rest_vertices d x hx
  have bp := B_pos d
  cases x with
  | left | right | first | last => contradiction
  | spacer => exact ⟨rfl,by change 0 < 2*B d; omega,Nat.le_refl _⟩
  | P => exact ⟨rfl,bp,by change B d ≤ 2*B d; omega⟩
  | Y => exact ⟨rfl,Nat.zero_lt_one,by change 1 ≤ 2*B d; omega⟩
  | Q l =>
    have pos := Nat.sub_pos_of_lt (LoadLimits.discount d l)
    have lim : σ d * (d.B - d.weight l) ≤ B d := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    exact ⟨rfl,Nat.mul_pos (scale_pos d) pos,Nat.le_trans lim (by omega)⟩
  | ordinary j =>
    have lim : σ d * Slots.weight j ≤ B d := Nat.mul_le_mul_left _ (LoadLimits.ordinary d j)
    exact ⟨rfl,Nat.mul_pos (scale_pos d) (LoadLimits.positive d j),Nat.le_trans lim (by omega)⟩

theorem middle : ((rest d).map (w d)).sum = M d := by
  unfold M
  exact congrArg List.sum (List.map_congr_left (fun x h => (rest_cost d x h).1))

private theorem bounded {X : Type} (f : X → Nat) (k : Nat) (xs : List X)
    (small : ∀ x ∈ xs, f x ≤ k) : (xs.map f).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := small x (by simp)
    have := ih (fun y mem => small y (by simp [mem]))
    omega

theorem target (two : 2 ≤ d.labels.length) : T d < 4 ^ count d := by
  apply Dimension.small d.B (n0 d) (M d) (A d) (h d) (by unfold Problem.B; omega) (width d)
  · rw [← middle]
    have bound := bounded (w d) (2*B d) (rest d) (fun x hx => (rest_cost d x hx).2.2)
    rw [Nat.mul_left_comm,← Nat.mul_assoc] at bound
    exact Nat.le_trans bound (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (show (rest d).length ≤ count d from by have := rest_length d; omega)))
  · exact (range d two).2

theorem heavy : B d < first d ∧ B d < last d := by
  have lo := LoadScale.lower (M d) (A d) (h d)
  have hi := (LoadScale.ends (M d) (A d) (h d))
  have wd := width d
  unfold first last
  omega

variable {m : Nat} (t : Labels d m) (test : Masks.Mask m → Bool)
def body : Body d (Point d) m where
  valid := test
  layout := t.layout
  u i := (t.row i).ends.1
  v i := (t.row i).ends.2
  inside i := (t.row i).inside
  left := .left
  right := .right
  P := Vertex.P
  Q := Vertex.Q
  Y := Vertex.Y
  ordinary := Vertex.ordinary
  fixed := fixed d
  w := w d
  offset := first d
  scale := σ d

theorem listed : (body d t test).all = .first :: .last :: rest d := by
  simp only [Body.all,Body.items,Body.lights,body,fixed,List.cons_append,rest]

theorem account : ((body d t test).all.map (body d t test).w).sum = first d + M d + last d := by
  rw [listed]
  change ((Vertex.first :: Vertex.last :: rest d).map (w d)).sum = _
  rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,middle]
  change first d + (last d + M d) = _
  omega

theorem pinned (x : Point d) (hx : x ∈ fixed d) : B d < w d x := by
  rcases List.mem_cons.mp hx with rfl|hx
  · exact (heavy d).1
  rcases List.mem_cons.mp hx with rfl|hx
  · exact (heavy d).2
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  change B d < 2*B d
  have := B_pos d
  omega

theorem baseline (x : ι → Bool) :
    mass (fixed d) (w d) ((body d t test).side ((body d t test).endpoint x)) = first d := by
  classical
  let b := body d t test
  let q := b.side (b.endpoint x)
  have yes : q .first := t.start_path _ _
  have no : ∀ v ∈ Vertex.last :: pads d, ¬ q v := by
    intro v hv hit
    have eq := t.reached (SingleCut.Column.choose x) (d.switches x)
      (u := v) (v := .left) hit
    rcases List.mem_cons.mp hv with rfl|hv
    · contradiction
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    contradiction
  have zero : ((Vertex.last :: pads d).map fun v => if q v then w d v else 0).sum = 0 := by
    rw [List.map_congr_left (g := fun _ => 0) (fun v hv => ite_eq_right (no v hv))]
    have zeros (l : List (Point d)) : (l.map (fun _ => (0:Nat))).sum = 0 := by
      induction l with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    exact zeros _
  change ((Vertex.first :: Vertex.last :: pads d).map fun v => if q v then w d v else 0).sum = _
  rw [List.map_cons,List.sum_cons,ite_eq_left yes,zero,Nat.add_zero]
  rfl

theorem design : (body d t test).Design where
  distinct := by intro l k e; exact Vertex.P.inj e
  large := by
    change (d.labels.map (Vertex.Y : ι × Bool → Point d)).length < σ d
    rw [List.length_map]
    exact Nat.lt_trans (enough d) (sizes d).2.2
  wp _ := rfl
  wq _ := rfl
  wo _ := rfl
  wy _ := rfl
  pinned := pinned d
  extra := by intro l h; contradiction
  neighbors := by
    rintro _ l x ⟨i,_,_,eq⟩
    exact (t.row i).neighbors l x eq
  spoke := t.spoke
  baseline := fun x _ => baseline d t test x

end
end Bridge.Padded

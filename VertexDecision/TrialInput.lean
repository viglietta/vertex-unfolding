import VertexDecision.TrialInteger
import VertexDecision.TrialGraph

namespace VertexDecision.DiskSection.Alg
open Flare DiskMap Cap

variable {A B D E F : Type}

abbrev Site (A B D : Type) := (A ⊕ D × Option Index) ⊕ B
abbrev Tile (F D : Type) := F ⊕ D × Panel

def keep : A ⊕ B → Site A B D
  | .inl x => .inl (.inl x)
  | .inr y => .inr y

structure Data (A B D E F : Type) where
  net : Network D E
  bits : ℕ
  faces : List F
  row : F → List (A ⊕ B)
  pos : A ⊕ B → P
  rim : D → Fin 3 → A ⊕ B
  m : ℚ
  q : ℚ
  t : ℚ
  rank : D → ℚ

namespace Data
variable (b : Data A B D E F)

def printer : Printer D E where
  net := b.net
  bits := b.bits
  rows := b.faces.map (fun f => (b.row f).map b.pos)
  frames d := ⟨b.pos ∘ b.rim d,b.m,b.q,b.t,b.rank d⟩

def location (d : D) : Pt → Site A B D
  | .inl i => keep (b.rim d (b.printer.order d i))
  | .inr i => .inl (.inr (d,i))

def outputRow : Tile F D → List (Site A B D)
  | .inl f => (b.row f).map keep
  | .inr (d,g) => (cycle g).map (b.location d)

def outputPoint [DecidableEq D] [DecidableEq E] (vs : List (Site A B D)) :=
  outputInt (b.printer.install b.pos) vs

structure Listed (uses : F → A ⊕ B → Prop) : Prop where
  all : ∀ f, f ∈ b.faces
  exact : ∀ f v, v ∈ b.row f ↔ uses f v
  once : ∀ f, (b.row f).Nodup

variable {b} {uses : F → A ⊕ B → Prop} (h : b.Listed uses)

include h in
theorem Listed.cover (x : A ⊕ B → V3) (he : ∀ v, embed (b.pos v) = x v) :
    Covers b.printer.rows (FaceOn x uses) := by
  have p (f : F) : presents ((b.row f).map b.pos) (FaceOn x uses f) := by
    intro y
    constructor
    · rintro ⟨v,r,rfl⟩
      exact ⟨b.pos v,List.mem_map.mpr ⟨v,(h.exact f v).mpr r,rfl⟩,he v⟩
    · rintro ⟨z,k,rfl⟩
      obtain ⟨v,r,rfl⟩ := List.mem_map.mp k
      exact ⟨v,(h.exact f v).mp r,(he v).symm⟩
  refine ⟨fun f => ⟨_,List.mem_map.mpr ⟨f,h.all f,rfl⟩,p f⟩,?_⟩
  intro xs hx
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨f,p f⟩

include h in
theorem Listed.bound [Fintype A] [Fintype B] :
    volume b.printer.rows ≤ b.faces.length*(1+Fintype.card (A ⊕ B)) := by
  unfold volume
  rw [Nat.mul_add,Nat.mul_one]
  apply Nat.add_le_add
  · simp [printer]
  rw [show b.faces.length = b.printer.rows.length from (List.length_map _).symm]
  apply charge_le
  intro xs hx
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
  rw [List.length_map]
  exact (h.once f).length_le_card

include h in
theorem Listed.spec {s : E} {G : Links D E} (n : b.net.Complete)
    (graph : b.net.G = G) (cut : b.net.s = s) (x : A ⊕ B → V3) (he : ∀ v, embed (b.pos v) = x v)
    {rim : D → Fin 3 → V3} (bd : ∀ d i, x (b.rim d i) = rim d i)
    {rank : D → ℝ} (r : ∀ d, (b.rank d:ℝ) = rank d) {M q t : ℝ}
    (m : (b.m:ℝ) = M) (q' : (b.q:ℝ) = q) (t' : (b.t:ℝ) = t) :
    b.printer.Spec G s (FaceOn x uses) rim rank M q t :=
  ⟨n,graph,cut,h.cover x he,fun d => funext fun i => (he _).trans (bd d i),r,
    fun _ => m,fun _ => q',fun _ => t'⟩

end Data
end VertexDecision.DiskSection.Alg

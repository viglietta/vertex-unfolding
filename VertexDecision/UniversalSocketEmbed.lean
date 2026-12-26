import VertexDecision.UniversalSocketBlock

noncomputable section
namespace VertexDecision.Universal.SocketBlock
open Flare Bar Bar.Node Piece Relation

variable {s : ℤ} {k : ℝ} {F : Type} {D : Board F} {r : Mark s k} {p : XY}

def mapPin (e : Piece → F) (a : Pin Piece) : Pin F :=
  ⟨e a.src,e a.dst,a.left,a.right⟩

structure Contains (D : Board F) (r : Mark s k) (p : XY) where
  e : Piece ↪ F
  control : ∀ i, ∀ q ∈ (board r p).corners i, q ∈ D.corners (e i)
  pins : ∀ a ∈ (board r p).pins, mapPin e a ∈ D.pins
  welds : ∀ a ∈ (board r p).welds, (e a.1,e a.2) ∈ D.welds ∨ (e a.2,e a.1) ∈ D.welds

def own (r : Mark s k) (p : XY) : Contains (board r p) r p where
  e := Function.Embedding.refl _
  control _ _ h := h
  pins _ h := h
  welds _ h := .inl h

namespace Contains

variable (c : Contains D r p)

def bank (up : Bool) : Node ↪ F :=
  ⟨fun i => c.e (rack up i),fun _ _ e => (Piece.rack.inj (c.e.injective e)).2⟩

def low (pos : 0 < s) : Install D s where
  node := c.bank false
  offset _ := p
  pos := pos
  control i q h := by
    apply c.control (rack false i)
    apply List.mem_map_of_mem
    rw [corners]
    split
    · exact .tail _ h
    exact h
  pins i h := c.pins _ (list_seam r p false i h)
  welds i h := c.welds _ (list_weld r p false i h)

def high : Upper D s where
  node := c.bank true
  offset _ := center s p true
  front b q h := by
    apply c.control (rack true (arm b 17))
    apply List.mem_map_of_mem
    change q ∈ upside (joint (arm b 17)) :: upperFront b
    exact .tail _ h
  pins i h := c.pins _ (list_seam r p true i h)
  welds i h := c.welds _ (list_weld r p true i h)

theorem fixed (pos : 0 < s) : Fixed (c.low pos) r (c.e stick) where
  fresh i := c.e.injective.ne (show stick ≠ rack false i by nofun)
  origin := c.control stick _ (by simp [board])
  tip := c.control stick _ (by simp [board])
  left := c.control stick _ (by simp [board])
  right := c.control stick _ (by simp [board])
  pivot := c.pins (base r p) (.head _)

def pendant : Pendant D r (c.e stick) where
  cap := c.e cap
  separate := c.e.injective.ne (by nofun)
  foot := c.control cap _ (by simp [board])
  first := c.control cap _ (by simp [board])
  last := c.control cap _ (by simp [board])
  pin := c.pins (tip r) (.tail _ (.head _))

def station (pos : 0 < s) : Station (c.low pos) c.high r (c.e stick) where
  rod := c.fixed pos
  pendant := c.pendant
  clearRod b := c.e.injective.ne (show stick ≠ rack true (arm b 17) by nofun)
  clearCap b := c.e.injective.ne (show cap ≠ rack true (arm b 17) by nofun)

theorem joined (up : Bool) (i : Node) : D.joined (c.bank up i) (c.bank up stem) := by
  apply upward (P:=fun t => D.joined (c.bank up t) (c.bank up stem)) (.refl _) _ i
  intro j h ih
  have e : D.seam (c.bank up (parent j)) (c.bank up j) :=
    ⟨⟨_,c.pins _ (list_seam r p up j h)⟩,c.welds _ (list_weld r p up j h)⟩
  exact .trans _ _ _ (.symm _ _ (.rel _ _ e)) ih

theorem path (up : Bool) (i : Node) : ReflTransGen D.adj (c.bank up stem) (c.bank up i) := by
  apply upward (P:=fun t => ReflTransGen D.adj (c.bank up stem) (c.bank up t)) .refl _ i
  intro j h ih
  exact ih.tail ⟨_,c.pins _ (list_seam r p up j h),.inl ⟨rfl,rfl⟩⟩

def side : Piece → Bool
  | rack up _ => up
  | _ => false

theorem connected (i : Piece) : ReflTransGen D.adj (c.bank (side i) stem) (c.e i) := by
  have h : ReflTransGen D.adj (c.bank false stem) (c.e stick) :=
    (c.path false (arm true 17)).tail ⟨_,c.pins (base r p) (.head _),.inl ⟨rfl,rfl⟩⟩
  cases i with
  | rack up j => exact c.path up j
  | stick => exact h
  | cap => exact h.tail ⟨_,c.pins (tip r) (.tail _ (.head _)),.inl ⟨rfl,rfl⟩⟩

theorem attach {a : F} (path : ∀ up, ReflTransGen D.adj a (c.bank up stem)) (i : Piece) :
    ReflTransGen D.adj a (c.e i) :=
  (path _).trans (c.connected i)

end Contains
end VertexDecision.Universal.SocketBlock

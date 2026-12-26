import VertexDecision.TwinDeck
import VertexDecision.GridScore

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology

open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

variable {x : A.Tile → V2} {η : ℝ}

variable {n m : ℕ} {τ : A.Lift sel}

variable {s : Seeds} {h' ν' depth' d' r' : ℝ}

open GridSweep

abbrev GridTables (A : Pins U K R) {j : A.Tile} (sel : Nonroot j → Fin 3) :=
  Data (Ordinary A.WallIndex sel) (Join j A.WallIndex) (A.sizeGrid sel)

def TableAt (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (S : A.Design sel) (h ν d r : ℝ) (T : GridTables A sel) :=
  let v := D.platform X pos δ S h ν d r
  let l := A.plan.arranged A.plates.special sel S.order
  (∀ i, xyz (T.base i).a = v (.inr (l i).a)) ∧
  (∀ i, xyz (T.base i).b = v (.inr (l i).b)) ∧
  (∀ i, xyz (T.base i).c = v (l i).c) ∧
  (∀ i t, xyz (T.top i t) = (D.facePlan X pos δ S h ν d r (fun _ => t) i).D) ∧
  ∀ i, (T.panel i).face = sheet v (A.plan.roof A.plates.special (chosen sel i))

def TableSize (T : GridTables A sel) (m : ℕ) :=
  (∀ i, SmallRat3 m (xyz (T.base i).a) ∧ SmallRat3 m (xyz (T.base i).b) ∧
    SmallRat3 m (xyz (T.base i).c)) ∧
  (∀ i r, SmallRat3 m (xyz (T.top i r))) ∧
  ∀ i, SmallRat3 m (xyz (T.panel i).a) ∧ SmallRat3 m (xyz (T.panel i).b) ∧
    SmallRat3 m (xyz (T.panel i).c)

theorem RoofCost.top (a : D.RoofCost X pos δ S h ν depth d r n) (c)
    (i : Fin (A.sizeGrid sel)) :
    SmallRat3 (8000*(n+1)) (D.facePlan X pos δ S h ν d r (fun _ => i) c).D := by
  let L := A.plan.arranged A.plates.special sel S.order
  have integer (l : ℕ) (p : l ≤ A.sizeGrid sel) : SmallRat n (l:ℝ) :=
    (SmallRat.count l).mono (p.trans a.grid)
  have z : SmallRat (1100*(n+1)) (D.upperLine h r + nudgeHeight i r) :=
    ((a.data.height.add (a.high.mul ((SmallRat.one 0).add a.curve))).add
      ((a.curve.mul ((integer i.val i.isLt.le).add (SmallRat.one 0))).div
        ((integer _ le_rfl).add (SmallRat.one 0)))).mono (by omega)
  have u := a.platform (.inr (L c).a)
  have v := a.platform (.inr (L c).b)
  have w := a.platform (L c).c
  have g := mix_cost (mix_cost u v (a.cuts c).side) w (a.cuts c).toward
  exact ⟨g.1.mono (by omega),g.2.1.mono (by omega),z.mono (by omega)⟩

private theorem pack {n : ℕ} {x : V3} (h : SmallRat3 n x) :
    ∃ p : Point, xyz p = x ∧ SmallRat3 n (xyz p) := by
  obtain ⟨a,k⟩ := h.1.toRat
  obtain ⟨b,l⟩ := h.2.1.toRat
  obtain ⟨c,m⟩ := h.2.2.toRat
  have e : xyz (a,b,c) = x := Prod.ext k (Prod.ext l m)
  exact ⟨_,e,e.symm ▸ h⟩

theorem RoofCost.table (a : D.RoofCost X pos δ S h ν depth d r n) :
    ∃ T, D.TableAt X pos δ S h ν d r T ∧ TableSize T (8000*(n+1)) := by
  let l := A.plan.arranged A.plates.special sel S.order
  let m := fun i : Join j A.WallIndex => A.plan.roof A.plates.special (chosen sel i)
  choose Y ok bits using fun i => pack ((a.platform i).mono (by omega : 1100*(n+1) ≤ 8000*(n+1)))
  choose P top size using fun i r => pack (a.top i r)
  let tri (t : Cap.Triangle (Belt R) A.Tile A.WallIndex) : GridSweep.Triangle :=
    ⟨Y (.inr t.a),Y (.inr t.b),Y t.c⟩
  let T : GridTables A sel := ⟨tri ∘ l,P,tri ∘ m⟩
  refine ⟨T,⟨fun i => ok _,fun i => ok _,fun i => ok _,top,?_⟩,
    fun i => ⟨bits _,bits _,bits _⟩,size,fun i => ⟨bits _,bits _,bits _⟩⟩
  intro i
  simp only [T,Function.comp_apply,tri,GridSweep.Triangle.face,ok]
  rfl

theorem TableAt.legal {T : GridTables A sel} (w : D.TableAt X pos δ S h ν d r T)
    (z : D.SetUp X pos S h ν depth d r)
    (o : A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
      (D.lifted X pos h r d) (D.dips X pos S h ν d r) (δ d) (D.platform X pos δ S h ν d r)) :
    T.Legal (deckFrame z.slots z.pr o)
      (fun i => sheet (D.platform X pos δ S h ν d r) (A.plan.roof A.plates.special (chosen sel i))) :=
  ⟨fun i _ => w.1 i,fun i _ => w.2.1 i,fun i _ => w.2.2.1 i,w.2.2.2.1,w.2.2.2.2⟩

end VertexDecision.Cap.Pins.Parameters

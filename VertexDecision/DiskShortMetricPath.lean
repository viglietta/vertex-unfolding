import VertexDecision.DiskShortMetricPanel

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare DiskStrict Branches Flare.Sections

variable (c : Profile) (t : ℝ) (W : V3) (i : Index) (s : Piece)

def Realizes :=
  let j := next i
  (∃ g : V3 → V2, Panel (c.foot i) (c.foot j) (c.point t i)
      (c.point t (next i)) t g ∧
      g (c.point t i) = s.a ∧ g (c.point t (next i)) = s.p ∧
      sheet (c.foot i) (c.foot j) (c.point t i) (c.point t (next i)) g = s.S) ∧
  (∃ g : V3 → V2, Panel (c.foot j) (c.foot (next j)) (c.point t j)
      (c.point t (next j)) t g ∧
      g (c.point t j) = s.q ∧ g (c.point t (next j)) = s.c ∧
      sheet (c.foot j) (c.foot (next j)) (c.point t j) (c.point t (next j)) g = s.T) ∧
  (∃ h, 500*c.C.M*t < h ∧ diagonal s.p h = s.w ∧ diagonal s.p (2*h) = s.q) ∧
  Join (c.point t i) (c.point t (next i)) (c.point t (next j)) W s.p s.w s.q s.u s.v

def beginAt (o : Index) (k : ℕ) := (⟨(o.val+2*k)%22,Nat.mod_lt _ (by decide)⟩ : Index)

theorem advance (o : Index) (k : ℕ) : beginAt o (k+1) = next (next (beginAt o k)) := by
  apply Fin.ext
  simp [beginAt,next,Fin.val_add,Index]
  omega

def label (o : Index) (i : Fin 11 × Bool) :=
  if i.2 then next (beginAt o i.1.val) else beginAt o i.1.val

theorem labels (o : Index) : Function.Bijective (label o) := by
  have base : ∀ i j, label 0 i = label 0 j → i=j := by decide
  have trans (i) : label o i = o + label 0 i := by
    apply Fin.ext
    unfold label
    split <;> simp [beginAt,next,Index,Fin.val_add]
    omega
  have inj : Function.Injective (label o) := by
    intro i j e
    rw [trans,trans] at e
    exact base i j (add_left_cancel e)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp [Index]⟩

structure Path (c : Profile) (t : ℝ) (W : V3) (o : Index) (z : V2) where
  part : Fin 11 → Piece
  first : (part 0).a = z
  fits : ∀ i, Realizes c t W (beginAt o i.val) (part i)
  link : ∀ i j, i.val+1 = j.val → (part i).c = (part j).a
  gap : ∀ i j, i.val+1 < j.val → Disjoint (part i).full (part j).full

theorem chain {c : Profile} {t : ℝ} {W : V3}
    (one : ∀ i z, ∃ s : Piece, Realizes c t W i s ∧ s.a = z)
    (o : Index) (z : V2) : Nonempty (Path c t W o z) := by
  choose F valid place using one
  let a := Nat.rec (motive := fun _ => V2) z (fun k x => (F (beginAt o k) x).c)
  let s := fun k => F (beginAt o k) (a k)
  have eq (k) : (s k).a = a k := place _ _
  have endpt (k) : (s k).c = a (k+1) := rfl
  have inc : StrictMono (fun k => (a k).1) := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (eq k) ▸ (s k).bounds.width
  exact ⟨⟨fun i => s i.val,eq 0,fun i => valid _ _,
    fun i j e => (endpt i.val).trans ((congrArg a e).trans (eq j.val).symm),
    fun i j e => (s i.val).bounds.apart (s j.val).bounds (by
      rw [endpt,eq]
      exact inc e)⟩⟩
variable {c : Profile} {t q : ℝ} {W : V3} {o : Index} {z : V2}

theorem Path.steps (s : Path c t W o z) {i j : Fin 11} (h : i.val+1 = j.val) :
    next (next (beginAt o i.val)) = beginAt o j.val ∧
    (s.part i).full ∩ (s.part j).full = {(s.part i).c} ∧
    (s.part i).T ∩ (s.part j).S = {(s.part i).c} ∧
    Disjoint (s.part i).before (s.part j).full ∧ Disjoint (s.part i).full (s.part j).after :=
  ⟨by rw [← h,advance],Piece.follows (s.link i j h)⟩

theorem Path.cover (s : Path c t W o z) (k : Index) :
    ∃! i : Fin 11 × Bool, label o i = k ∧
      Realizes c t W (beginAt o i.1.val) (s.part i.1) := by
  obtain ⟨i,e⟩ := (labels o).2 k
  exact ⟨i,⟨e,s.fits _⟩,fun _ a => (labels o).1 (a.1.trans e.symm)⟩

theorem Close.walk (near : c.Close t) (ok : c.C.Valid q) (tp : 0 < t)
    (tall : Tall c.C.O W (1000*c.C.M*t)) (o : Index) (z : V2) :
    Nonempty (Path c t W o z) := by
  apply chain
  intro i a
  obtain ⟨g,r,init⟩ := near.panel ok tp i false a
  let p := g (c.point t (next i))
  obtain ⟨h,u,v,large,_,caps⟩ := near.pair ok tp tall i p
  let w := diagonal p h
  let finish := diagonal p (2*h)
  obtain ⟨f,s,atEnd⟩ := near.panel ok tp (next i) false finish
  change f (c.point t (next i)) = finish at atEnd
  have m := s.span
  rw [atEnd] at m
  have hp : 0 < h := lt_trans
    (mul_pos (mul_pos (by norm_num) (by linarith only [c.C.big])) tp) large
  have lower : w.2 < p.2 := sub_lt_self _ hp
  have len := r.rigid (c.point t (next i)) (c.point t i)
    (.inr (.inr (.inr rfl))) (.inr (.inr (.inl rfl)))
  have step := caps.block r.span m (r.above tp) lower len r.horizontal
  let tile : Piece := ⟨_,p,w,finish,_,u,v,_,_,step⟩
  exact ⟨tile,⟨⟨g,r,rfl,rfl,rfl⟩,⟨f,s,atEnd,rfl,rfl⟩,⟨h,large,rfl,rfl⟩,caps⟩,init⟩

structure Works (c : Profile) (t : ℝ) (W : V3) : Prop where
  high : t < c.level.atPt W
  avoids : c.Avoids t W
  proper : ∀ b d i j x,
    Hull (c.face t W b i) x ∧ Hull (c.face t W d j) x ↔
      Hull (fun y => c.face t W b i y ∧ c.face t W d j y) x
  planar : ∀ b i, ∃ l : Form, (∀ x, c.face t W b i x → l.atPt x = 0) ∧ ∃ x, l.atPt x ≠ 0
  sides : ∀ i, Across (c.lateral t i) (c.lateral t (next i))
  caps : ∀ i, Across (c.crown t W i) (c.crown t W (next i))
  ledges : ∀ i, Across (c.lateral t i) (c.crown t W i)
  paths : ∀ o z, Nonempty (Path c t W o z)

theorem Close.assemble (near : c.Close t) (ok : c.C.Valid q) (tp : 0 < t) :
    ∃ j : Fin 29, c.Works t (c.C.candidate q (1000*c.C.M*t) j) := by
  have l : t < 1000*c.C.M*t := by linarith only [mul_le_mul_of_nonneg_right c.C.big tp.le,tp]
  obtain ⟨j,h,a,tall,ledge⟩ := c.tips ok tp l
  exact ⟨j,h,a,c.proper tp h,c.planar tp h,c.lateral_seam tp,c.crown_seam tp h,ledge,
    near.walk ok tp tall⟩

end VertexDecision.DiskSection.ShortBand.Profile

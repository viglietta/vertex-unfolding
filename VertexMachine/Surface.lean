import VertexMachine.Parse
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word}
  {z : A → ℤ} {v f : A → ℕ}

theorem readZ (h : Starts w fun x => Binary.integer (z x)) : Zval w z := by
  obtain ⟨t,p⟩ := h
  have a := p.tail.numBits.call Bridge.Emit.Q.cast_poly
  simp only [Bridge.Emit.Q.cast_spec] at a
  have b := subQ (a:=fun _ => 0) (Fast.const _) a
  refine (p.sign.branch b a).change fun x => ?_
  simp only [Binary.integer,List.cons_append,List.tail_cons,
    List.headD_cons,decide_eq_true_eq,← bits_number,zero_sub]
  rw [show Bloom.Search.Binary.number (Binary.number (z x).natAbs ++ t x) =
      ((z x).natAbs,t x) from read_eq _ _]
  have e : (if z x < 0 then -((z x).natAbs:ℤ) else ((z x).natAbs:ℤ)) = z x := by
    split <;> omega
  split
  · rename_i l
    rw [ite_eq_left l] at e
    exact congrArg ratWord (by simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (Int.cast (R:=ℚ)) e)
  · rename_i l
    rw [ite_eq_right l] at e
    exact congrArg ratWord (by simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (Int.cast (R:=ℚ)) e)

structure XYZ (w : A → Word) (p : A → Point) : Prop where
  x : Zval w fun i => (p i).1
  y : Zval w fun i => (p i).2.1
  z : Zval w fun i => (p i).2.2

theorem readXYZ {p : A → Point} (h : Starts w (fun x => Binary.point (p x))) : XYZ w p := by
  obtain ⟨t,q⟩ := h
  simp only [Binary.point,List.append_assoc] at q
  have b := q.call skipZ.short.time
  simp only [skipZ.spec] at b
  have c := b.call skipZ.short.time
  simp only [skipZ.spec] at c
  exact ⟨readZ ⟨_,q⟩,readZ ⟨_,b⟩,readZ ⟨_,c⟩⟩

theorem XYZ.square {a b : A → ℤ} (x : Zval w a) (y : Zval w b) :
    Zval w (fun i => (a i - b i)^2) := by
  have t := subQ x y
  exact (mulQ t t).change fun i => by simp [sq]

theorem XYZ.dist {p q : A → Point} (a : XYZ w p) (b : XYZ w q) :
    Zval w fun i => distSq (p i) (q i) := by
  have k := addQ (addQ (square a.x b.x) (square a.y b.y)) (square a.z b.z)
  exact k.change fun i => by simp [distSq]

theorem readIndices {l : (x : A) → List (Fin (v x))} (k : Len w v)
    (p : Starts w fun x => Binary.pack Binary.number ((l x).map Fin.val)) : Indices w l := by
  have n : Len w (fun x => (l x).length) := changeNat (listLen p) (fun _ => List.length_map _)
  have r := enum n
  have t : Rows w (fun x => List.finRange (l x).length) (fun x i => key ((l x).get i)) := by
    apply Rows.transform r
    intro B u j i g h
    obtain ⟨tail,fast⟩ := p
    let a (b : B) : Fin ((l (j b)).map Fin.val).length :=
      ⟨(i b).val,by simp⟩
    have y := fetch skipN (l:=fun b => (l (j b)).map Fin.val)
      ⟨fun b => tail (j b),fast.via j g⟩ a h
    have eq (b : B) : ((l (j b)).map Fin.val).get (a b) = ((l (j b)).get (i b)).val := by
      simp [a]
    simp only [eq] at y
    exact readMagnitude y (k.via j g) (fun b => Nat.le_of_lt (Fin.isLt _))
  refine t.change fun x => ?_
  dsimp only
  rw [← Function.comp_def,← List.map_map,List.map_get_finRange]

abbrev Ix (w : A → Word) {n : A → ℕ} (i : (x : A) → Fin (n x)) :=
  Len w fun x => (i x).val

structure Access (w : A → Word) {f v : A → ℕ} (a : (x : A) → Indexed (f x) (v x)) : Prop where
  faces : Len w f
  verts : Len w v
  root : Ix w (fun x => (a x).root)
  row : ∀ {B : Type} {u : B → Word} (j : B → A) (i : (b : B) → Fin (f (j b))),
    Fast u (fun b => w (j b)) → Ix u i → Indices u fun b => (a (j b)).row (i b)
  point : ∀ {B : Type} {u : B → Word} (j : B → A) (i : (b : B) → Fin (v (j b))),
    Fast u (fun b => w (j b)) → Ix u i → XYZ u fun b => (a (j b)).coord (i b)

variable {a : (x : A) → Indexed (f x) (v x)}

theorem Access.via (h : Access w a) (j : B → A) (p : Fast u fun x => w (j x)) :
    Access u (fun x => a (j x)) :=
  ⟨h.faces.via j p,h.verts.via j p,h.root.via j p,
    fun i z e => h.row (fun x => j (i x)) z (p.via i e),
    fun i z e => h.point (fun x => j (i x)) z (p.via i e)⟩

theorem Access.atRow (h : Access w a) {i : (x : A) → Fin (f x)} (s : Ix w i) :
    Indices w fun x => (a x).row (i x) := h.row id i (Fast.self _) s

theorem Access.atPoint (h : Access w a) {i : (x : A) → Fin (v x)} (s : Ix w i) :
    XYZ w fun x => (a x).coord (i x) := h.point id i (Fast.self _) s

def Good := {t : Table // t.valid}
def original (x : Good) := Binary.table x.val

theorem positive (x : Good) : 0 < x.val.rows.length ∧ 0 < x.val.coordinates.length := by
  obtain ⟨_,p,_⟩ := x.property
  exact p.read_ok.choose

def view (x : Good) := x.val.read (positive x)

theorem view_row (x : Good) (i : Fin x.val.rows.length) :
    x.val.rows.get i = ((view x).row i).map Fin.val := by
  obtain ⟨_,⟨u,e,_⟩,_⟩ := x.property
  simp only [view,Table.read,Table.atFace u e,Table.invert]

theorem access : Access original view := by
  have p : Starts original (fun x => Binary.pack Binary.point x.val.coordinates) :=
    ⟨fun x => Binary.pack (Binary.pack Binary.number) x.val.rows,Fast.self _⟩
  have s : Fast original (fun x => Binary.pack (Binary.pack Binary.number) x.val.rows) :=
    ((Fast.self original).call skipP.list.short.time).change fun _ => skipP.list.spec _ _
  refine ⟨listLen (whole s),listLen p,Len.const 0,?_,?_⟩
  · intro B u j i g h
    have l := fetch skipN.list (whole (s.via j g)) i h
    simp only [view_row] at l
    exact readIndices ((listLen p).via j g) l
  · intro B u j i g h
    obtain ⟨t,b⟩ := p
    exact readXYZ (fetch skipP ⟨fun x => t (j x),b.via j g⟩ i h)

end
end VertexMachine

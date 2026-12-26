import VertexMachine.PrintProduct
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A : Type} {w : A → Word}

theorem Rows.packMap {X : A → Type} {Y : Type} {l : (x : A) → List (X x)}
    {c : (x : A) → X x → Word} (h : Rows w l c) (e : Y → Word)
    (k : (x : A) → X x → Y)
    (p : ∀ {B : Type} {u : B → Word} (j : B → A) (v : ∀ b, X (j b)),
      Fast u (fun b => w (j b)) → Fast u (fun b => c (j b) (v b)) →
      Fast u (fun b => e (k (j b) (v b)))) :
    Fast w (fun x => Binary.pack e ((l x).map (k x))) := by
  have r := Rows.transform h (d:=fun x i => e (k x i)) p
  refine ((Rows.size h).code.cat (Rows.collect r)).change fun x => ?_
  simp only [Binary.pack,List.length_map,List.flatMap_map]
  rfl

private theorem toInteger (d : ℕ) (q : ℚ) (h : q.den ∣ d) :
    (d : ℚ) * q = ((Alg.canon q).int d : ℚ) := by
  apply Rat.cast_injective (α:=ℝ)
  rw [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,
    Dilation.Fraction.scaled _ _ h,Alg.canon_real]

theorem QXYZ.scale {p : A → Alg.P} (h : QXYZ w p) {d : A → ℕ}
    (m : Qval w (fun x => (d x:ℚ)))
    (div : ∀ i, (p i).1.den * (p i).2.1.den * (p i).2.2.den ∣ d i) :
    XYZ w (fun x => ((Alg.canon (p x).1).int (d x),
      (Alg.canon (p x).2.1).int (d x),(Alg.canon (p x).2.2).int (d x))) := by
  refine ⟨(mulQ m h.x).change fun x => congrArg ratWord (toInteger _ _ ?_),
    (mulQ m h.y).change fun x => congrArg ratWord (toInteger _ _ ?_),
    (mulQ m h.z).change fun x => congrArg ratWord (toInteger _ _ ?_)⟩
  · exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (div x)
  · exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (div x)
  · exact dvd_trans (dvd_mul_left _ _) (div x)

theorem XYZ.emit {p : A → Point} (h : XYZ w p) : Fast w (fun x => Binary.point (p x)) :=
  ((emitInt h.x).cat (emitInt h.y)).cat (emitInt h.z)

theorem printTable {F V : A → Type} [∀ x, DecidableEq (V x)]
    {fs : ∀ x, List (F x)} {vs : ∀ x, List (V x)} {fc : ∀ x, F x → Word}
    {vc : ∀ x, V x → Word} {p : ∀ x, V x → Alg.P} {row : ∀ x, F x → List (V x)}
    (faces : Rows w fs fc) (vertices : Rows w vs vc)
    (inj : ∀ x, Function.Injective (vc x)) (all : ∀ x v, v ∈ vs x)
    (pos : ∀ {B : Type} {u : B → Word} (j : B → A) (v : ∀ b, V (j b)),
      Fast u (fun b => w (j b)) → Fast u (fun b => vc (j b) (v b)) →
      QXYZ u (fun b => p (j b) (v b)))
    (corners : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ b, F (j b)),
      Fast u (fun b => w (j b)) → Fast u (fun b => fc (j b) (i b)) →
      Rows u (fun b => row (j b) (i b)) (fun b => vc (j b))) :
    Fast w (fun x => Binary.table (Table.write (fs x) (vs x)
      (Alg.outputInt (p x) (vs x)) (row x))) := by
  let weight (x : A) (v : V x) :=
    (p x v).1.den * (p x v).2.1.den * (p x v).2.2.den
  have ws : Rows w (fun x => (vs x).map (weight x)) (fun _ => natBits) := by
    have z := Rows.transform vertices (d:=fun x v => natBits (weight x v))
      fun j v a b => (pos j v a b).den
    exact z.change fun _ => by rw [List.map_map]; rfl
  have m := castBits (natProduct ws)
  apply Fast.cat
  · apply Rows.packMap vertices Binary.point (fun x => Alg.outputInt (p x) (vs x))
    intro B u j v a b
    have d := m.via j a
    have s := (pos j v a b).scale (d:=fun b => ((vs (j b)).map (weight (j b))).prod) d
      (fun i => List.dvd_prod (List.mem_map.mpr ⟨v i,all _ _,rfl⟩))
    exact s.emit
  · apply Rows.packMap faces (Binary.pack Binary.number)
      (fun x i => (row x i).map fun v => (vs x).idxOf v)
    intro B u j i a b
    apply Rows.packMap (corners j i a b) Binary.number (fun y v => (vs (j y)).idxOf v)
    intro C z k v t r
    exact emitNat (Source.index (Rows.via (Rows.via vertices j a) k t)
      (fun y => inj _) v r)

end
end VertexMachine

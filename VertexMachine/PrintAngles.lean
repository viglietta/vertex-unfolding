import VertexMachine.PrintFamily
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod Small)
open Param (constant)
namespace Print
variable {A B : Type} {w : A → Word} {u : B → Word}
  {D : A → Type} [∀ x, Fintype (D x)]
  {d : ∀ x, D x → Word} {p : ∀ x, D x → Fin 3 → Alg.P} {m : A → ℚ}

abbrev All (w : A → Word) {D : A → Type} [∀ x, Fintype (D x)] (d : ∀ x, D x → Word) :=
  Family w (fun x => @Finset.univ (D x) _) d

theorem allPair {Y : A → Type} [∀ x, Fintype (Y x)] {e : ∀ x, Y x → Word}
    (h : All w d) (t : All w e) : All w (fun x => prod (d x) (e x)) := by
  obtain ⟨l,z,r⟩ := h
  obtain ⟨n,g,b⟩ := t
  refine ⟨_,Source.crossed z g,fun x i => ?_⟩
  rcases i with ⟨a,j⟩
  simp [Restrict.cross,r,b]

theorem allFin {n : A → ℕ} (h : Len w n) :
    All w (D:=fun x => Fin (n x)) (fun _ => key) :=
  ⟨_,enum h,fun _ _ => by simp⟩

theorem allOpt (h : All w d) : All w (fun x => opt (d x)) := by
  obtain ⟨l,z,r⟩ := h
  have s : Rows w (fun x => (l x).map some) (fun x => opt (d x)) :=
    Rows.map z (fun _ _ _ a => (Fast.const [true]).cat a)
  refine ⟨_,Source.push (i:=fun _ => none) (Fast.const [false]) s,fun x i => ?_⟩
  cases i <;> simp [r]

omit [∀ x, Fintype (D x)] in
theorem optCase {i : ∀ x, Option (D x)} {f : ∀ x, Option (D x) → Word}
    (h : Fast w (fun x => opt (d x) (i x)))
    (a : Fast w (fun x => f x none))
    (b : ∀ {B : Type} {u : B → Word} (j : B → A) (v : ∀ b, D (j b)),
      Fast u (fun b => w (j b)) → Fast u (fun b => d (j b) (v b)) →
      Fast u (fun b => f (j b) (some (v b)))) : Fast w fun x => f x (i x) := by
  let r (z : Σ x, D x) := pairWords (w z.1) (d z.1 z.2)
  obtain ⟨_,n,t⟩ := b (u:=r) Sigma.fst Sigma.snd (left (Fast.self r)) (right (Fast.self r))
  have s := (Fast.self w).pair h.tail
  refine (h.sign.branch (s.call n) a).change fun x => ?_
  cases i x with
  | none => rfl
  | some y => exact t ⟨x,y⟩

theorem splitAngle {q i : A → ℚ} (r : Qval w q) (s : Qval w i) :
    Qval w fun x => Angle.split (q x) (i x) :=
  addQ (divQ (subQ (subQ (mulQ (constant 2) s) r) (constant 1)) (mulQ (constant 2) r))
    (divQ (constant 1) (mulQ (constant 2) r))

theorem atAngle {q : A → Alg.P} {t k : A → ℚ} (r : QXYZ w q) (s : Qval w t) (a : Qval w k) :
    Qval w fun x => Angle.atAngle (q x) (t x) (k x) :=
  addQ (mulQ a r.x) (subQ r.y (mulQ s r.z))

structure Angles (w : A → Word) {D : A → Type} [∀ x, Fintype (D x)] (d : ∀ x, D x → Word)
    (p : ∀ x, D x → Fin 3 → Alg.P) (m : A → ℚ) : Prop where
  family : All w d
  inj : ∀ x, Function.Injective (d x)
  scale : Qval w m
  point : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ y, D (j y)),
    Fast u (fun y => w (j y)) → Fast u (fun y => d (j y) (i y)) → ∀ k,
    QXYZ u (fun y => p (j y) (i y) k)

namespace Angles
theorem via (h : Angles w d p m) (j : B → A) (r : Fast u (fun x => w (j x))) :
    Angles u (fun x => d (j x)) (fun x => p (j x)) (fun x => m (j x)) :=
  ⟨h.family.via j r,fun _ => h.inj _,h.scale.via j r,
    fun k i s => h.point (fun y => j (k y)) i (r.via k s)⟩

variable [∀ x, DecidableEq (D x)]
theorem size (h : Angles w d p m) : Len w (fun x => Fintype.card (D x)) :=
  changeNat (h.family.card h.inj) fun _ => Finset.card_univ

theorem count (h : Angles w d p m) : Qval w (fun x => Angle.count (D x)) :=
  addQ (Param.castQ h.size) (constant 1)

def entry {D : Type} [Fintype D] (d : D → Word) : Angle.Entry D → Word :=
  prod d (prod d (prod key (prod key (opt key))))

theorem entries (h : Angles w d p m) : All w (fun x => entry (d x)) := by
  have z : All w (D:=fun _ => Fin 3) (fun _ => key) := allFin (Len.const 3)
  exact allPair h.family (allPair h.family (allPair z
    (allPair z (allOpt (allFin (h.size.add (Len.const 1)))))))

theorem event {v : ∀ x, Angle.Entry (D x)} (h : Angles w d p m)
    (e : Fast w (fun x => entry (d x) (v x))) :
    Qval w (fun x => Angle.event (p x) (v x)) := by
  unfold entry prod at e
  have s := h.point id (fun x => (v x).1) (Fast.self _) (left e)
  have t := h.point id (fun x => (v x).2.1) (Fast.self _) (left (right e))
  have z := right (right e)
  have a := chooseXYZ (Board.byPairs (left z)) (p:=fun i x => p x (v x).1 i) s
  have b := chooseXYZ (Board.byPairs (left (right z))) (p:=fun i x => p x (v x).2.1 i) t
  let f (x : A) (j : Option (Fin (Fintype.card (D x)+1))) :=
    j.elim (0:ℚ) (fun i => Angle.split (Angle.count (D x)) (i.val+1))
  have r : Qval w (fun x => f x (v x).2.2.2.2) := by
    apply optCase (f:=fun x j => ratWord (f x j)) (right (right z)) (constant 0)
    intro B u j i p q
    exact splitAngle (h.count.via j p) (addQ (Param.castQ (n:=fun y => (i y).val) q) (constant 1))
  exact divQ (subQ (subQ b.y (mulQ r b.z)) (subQ a.y (mulQ r a.z))) (subQ a.x b.x)

theorem events (h : Angles w d p m) :
    Family w (fun x => Angle.events (m x) (p x)) (fun _ => ratWord) := by
  have q := divQ (constant 1) (mulQ (mulQ (constant 120) h.scale) h.count)
  apply Family.add _ q
  apply Family.add _ (Param.negQ q)
  apply Family.image h.entries
  exact fun j _ e s => (h.via j e).event s
end Angles
end Print

end
end VertexMachine

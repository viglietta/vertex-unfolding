import Std
import Bloom.Foundations

namespace Bloom.Logic

abbrev Word (m : Nat) := Fin m → Bool
abbrev Pair (m : Nat) := Fin m × Bool
abbrev Reg (m : Nat) := Pair m → Bool
abbrev Low (m : Nat) (A : Type) := Sum (Pair m) (Sum (Pair m) A)
def pairs (m : Nat) := (List.finRange m).flatMap fun j => [(j,true),(j,false)]

structure State (m : Nat) (A : Type) where
  X : Reg m
  Y : Reg m
  aux : A → Bool
  z : Bool

structure Test (m : Nat) (A : Type) where
  weight : Low m A → Nat
  as : List A
  allAux : ∀ j, j ∈ as
  nd : as.Nodup
  T : Nat
  first : Fin m
  second : Fin m

variable {m : Nat} {A : Type}

def sumBits {I : Type} (xs : List I) (w : I → Nat) (b : I → Bool) :=
  (xs.map fun i => if b i then w i else 0).sum

def ell (t : Test m A) (b : State m A) :=
  sumBits (pairs m) (fun i => t.weight (.inl i)) b.X +
  sumBits (pairs m) (fun i => t.weight (.inr (.inl i))) b.Y +
  sumBits t.as (fun i => t.weight (.inr (.inr i))) b.aux

def K (t : Test m A) := ell t ⟨fun _ => true,fun _ => true,fun _ => true,false⟩

def encode (x : Word m) : Reg m := fun i => x i.1 == i.2
def read (X : Reg m) : Word m := fun i => X (i,true)

structure Graph (t : Test m A) (Adj : Word m → Word m → Prop) (s f : Word m) : Prop where
  positive : 1 ≤ t.T
  bounded : t.T ≤ K t
  symm : ∀ {x y}, Adj x y → Adj y x
  source : Adj s s
  finish : Adj f f
  startBit : s t.first = true
  endBit : f t.second = true
  uniqueStart : ∀ {x y}, Adj x y → x t.first = true → x = s
  uniqueEnd : ∀ {x y}, Adj x y → y t.second = true → y = f
  decode : ∀ b, ell t b = t.T →
    b.X = encode (read b.X) ∧ b.Y = encode (read b.Y) ∧ Adj (read b.X) (read b.Y)
  witness : ∀ {x y}, Adj x y → ∃ a, ell t ⟨encode x,encode y,a,false⟩ = t.T

def Flip {I : Type} (x y : I → Bool) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def Change (a b : State m A) : Prop :=
  (a.z = b.z ∧ a.Y = b.Y ∧ a.aux = b.aux ∧ Flip a.X b.X) ∨
  (a.z = b.z ∧ a.X = b.X ∧ a.aux = b.aux ∧ Flip a.Y b.Y) ∨
  (a.z = b.z ∧ a.X = b.X ∧ a.Y = b.Y ∧ Flip a.aux b.aux) ∨
  (a.z ≠ b.z ∧ a.X = b.X ∧ a.Y = b.Y ∧ a.aux = b.aux)

end Bloom.Logic

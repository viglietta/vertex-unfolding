import Bridge.Wire
import ConvexUnfolding.Machines.RegisteredPairMaps

namespace Bridge.Binary

open Complexity SingleCut ConvexUnfolding Wire
open Complexity.StackPair ConvexUnfolding.SectionE.RegisteredPairMaps

def encode (bits a z : Word) := pairWords bits (pairWords a z)

def unpack (w : Word) : Option (Word × Word × Word) := do
  let (bits,p) ← decodePair w
  let (a,z) ← decodePair p
  return (bits,a,z)

@[simp] theorem unpack_encode (bits a z : Word) : unpack (encode bits a z) = some (bits,a,z) := by
  simp [unpack,encode]

theorem exact_input {x bits a z : Word} (e : unpack x = some (bits,a,z)) :
    x = encode bits a z := by
  cases u : decodePair x with
  | none => simp [unpack,u] at e
  | some p =>
    obtain ⟨w,q⟩ := p
    cases v : decodePair q with
    | none => simp [unpack,u,v] at e
    | some r =>
      obtain ⟨y,s⟩ := r
      have main := (decodePair_eq_some_iff _ _ _).mp u
      have sub := (decodePair_eq_some_iff _ _ _).mp v
      simp [unpack,u,v] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      rw [main,sub]; rfl

def cuts (k : Nat) (a : Word) : Masks.Mask k := fun i => !(a.getD i.val false)

theorem read (k : Nat) (a : Masks.Mask k) : cuts k (hinges a) = a := by
  funext i
  simp [cuts,List.getD_eq_getElem?_getD,hinges]

theorem write {k : Nat} {a : Word} (h : a.length = k) : hinges (cuts k a) = a := by
  apply List.ext_getElem ((hingeCount _).trans h.symm)
  intro i hi hj
  simp [hinges,cuts,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

def endpoint {m : Nat} (bits : Word) (a : Masks.Mask m) := hinges (pad (Width bits) a)

def instanceWord {m : Nat} (bits : Word) (a z : Masks.Mask m) :=
  encode bits (endpoint bits a) (endpoint bits z)

theorem length {m : Nat} (bits : Word) (a z : Masks.Mask m) :
    (instanceWord bits a z).length = 11*bits.length+2 := by
  simp only [instanceWord,encode,pairWords_length,endpoint,hingeCount,Width]
  omega

def run (rule : Rule) (w : Word) : Bool :=
  match unpack w with
  | none => false
  | some (bits,a,z) =>
    if a.length = Width bits ∧ z.length = Width bits then
      Decision.decidePath (test rule bits) (cuts (Width bits) a) (cuts (Width bits) z)
    else false

def language (r : Rule) : Language := fun w => run r w = true

theorem on_mesh {bits : Word} {M : MaskAdapter.Mesh} {m : Nat} (rule : Rule)
    (parsed : BinaryTarget.parseMesh bits = some M) (size : m = M.edges.length)
    (a z : Masks.Mask m) :
    language rule (instanceWord bits a z) ↔ connected rule bits a z = true := by
  simp only [language,run,instanceWord,unpack_encode,endpoint,hingeCount,read,ite_true,true_and]
  exact Wire.path _ parsed size a z

theorem exact (r : Rule) (w : Word) :
    language r w ↔ ∃ (bits : Word) (M : MaskAdapter.Mesh) (a z : Masks.Mask M.edges.length),
      BinaryTarget.parseMesh bits = some M ∧ w = instanceWord bits a z ∧
        connected r bits a z = true := by
  constructor
  · intro ok
    unfold language run at ok
    cases e : unpack w with
    | none => simp [e] at ok
    | some v =>
      obtain ⟨bits,l,u⟩ := v
      rw [e] at ok
      simp only at ok
      split at ok
      · rename_i size
        let a := cuts (Width bits) l
        let z := cuts (Width bits) u
        obtain ⟨va,vz,_⟩ := (Decision.decidePath_iff (test r bits) a z).mp ok
        obtain ⟨M,p,_⟩ := shape va
        have le : M.edges.length ≤ Width bits := BinaryTarget.parseMesh_edge_bound _ _ p
        have ea := exact_mask p rfl le va
        have ez := exact_mask p rfl le vz
        refine ⟨bits,M,trim le a,trim le z,p,?_,?_⟩
        · rw [exact_input e,instanceWord,endpoint,endpoint,ea,ez]
          rw [show hinges a = l from write size.1,show hinges z = u from write size.2]
        · apply (Wire.path r p rfl _ _).mp
          rw [ea,ez]
          exact ok
      · contradiction
  · rintro ⟨bits,M,a,z,p,rfl,path⟩
    exact (on_mesh r p rfl a z).mpr path

theorem assemble (f g h : Word → Word) (pf : PolyTime f) (pg : PolyTime g) (ph : PolyTime h) :
    PolyTime (fun x => encode (f x) (g x) (h x)) :=
  pairWith_polyTime _ _ pf (pairWith_polyTime _ _ pg ph)

end Bridge.Binary

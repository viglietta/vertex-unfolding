module

public import Complexity.Classes

/-!
# The literal CUN-v1 binary parser

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
This is a total executable parser for the grammar. Record counts
are checked against remaining input length before count-controlled loops.
There is no geometric validity or machine-time assumption in the input.
-/

@[expose] public section

namespace ConvexUnfolding.BinaryTarget

abbrev Word := Complexity.Word

def bitValue (b : Bool) : Nat := if b then 1 else 0

def evalBits (a : Nat) : Word → Nat
  | [] => a
  | b :: bs => evalBits (2*a+bitValue b) bs

def readBits : Nat → Nat → Word → Option (Nat × Word)
  | 0, a, bs => some (a,bs)
  | _+1, _, [] => none
  | k+1, a, b::bs => readBits k (2*a+bitValue b) bs

theorem readBits_append (payload suffix : Word) (a : Nat) :
    readBits payload.length a (payload++suffix) = some (evalBits a payload,suffix) := by
  induction payload generalizing a with
  | nil => rfl
  | cons b bs ih => simpa [readBits,evalBits] using ih (2*a+bitValue b)

theorem readBits_decompose (k a : Nat) (bits : Word) (n : Nat) (tail : Word)
    (h : readBits k a bits = some (n,tail)) :
    ∃ front : Word, front.length=k ∧ bits=front++tail ∧ n=evalBits a front := by
  induction k generalizing a bits with
  | zero =>
      simp only [readBits,Option.some.injEq,Prod.mk.injEq] at h
      exact ⟨[],rfl,by simpa using h.2,by simpa [evalBits] using h.1.symm⟩
  | succ k ih =>
      cases bits with
      | nil => simp [readBits] at h
      | cons b bs =>
          obtain ⟨p,hp,he,hn⟩ := ih (2*a+bitValue b) bs h
          refine ⟨b::p,by simp [hp],?_,?_⟩
          · simp [he]
          · simpa [evalBits] using hn

theorem evalBits_pos (a : Nat) (bits : Word) (ha : 0<a) : 0<evalBits a bits := by
  induction bits generalizing a with
  | nil => exact ha
  | cons b bs ih => exact ih (2*a+bitValue b) (by omega)

def scanNat (zeros : Nat) : Word → Option (Nat × Word)
  | [] => none
  | false::bs => scanNat (zeros+1) bs
  | true::bs => (readBits zeros 1 bs).map fun p => (p.1-1,p.2)

def parseNat : Word → Option (Nat × Word) := scanNat 0

/-- Conventional Elias gamma of `n+1`: zeros, one, and exactly that many bits. -/
def NatCode (n : Nat) (code : Word) : Prop :=
  ∃ payload : Word, code=List.replicate payload.length false ++ true::payload ∧
    n+1=evalBits 1 payload

theorem scanNat_zeros (z k : Nat) (bits : Word) :
    scanNat k (List.replicate z false ++ true::bits) =
      (readBits (k+z) 1 bits).map (fun p => (p.1-1,p.2)) := by
  induction z generalizing k with
  | zero => simp [scanNat]
  | succ z ih =>
      simpa [List.replicate_succ,scanNat,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (k+1)

theorem scanNat_decompose (bits : Word) (k n : Nat) (tail : Word)
    (h : scanNat k bits = some (n,tail)) :
    ∃ z payload, payload.length=k+z ∧
      bits=List.replicate z false ++ true::payload ++ tail ∧ evalBits 1 payload=n+1 := by
  induction bits generalizing k with
  | nil => simp [scanNat] at h
  | cons b bs ih =>
      cases b with
      | false =>
          obtain ⟨z,p,hp,he,hn⟩ := ih (k+1) h
          refine ⟨z+1,p,by omega,?_,hn⟩
          simpa [List.replicate_succ] using congrArg (false::·) he
      | true =>
          cases hr : readBits k 1 bs with
          | none => simp [scanNat,hr] at h
          | some pair =>
              rcases pair with ⟨v,t⟩
              simp only [scanNat,hr,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
              obtain ⟨p,hp,he,hv⟩ := readBits_decompose k 1 bs v t hr
              have hvpos := evalBits_pos 1 p (by omega)
              refine ⟨0,p,by simpa using hp,?_,by omega⟩
              simp [he,h.2]

theorem parseNat_correct (bits : Word) (n : Nat) (tail : Word) :
    parseNat bits=some (n,tail) ↔ ∃ code, NatCode n code ∧ bits=code++tail := by
  constructor
  · intro h
    obtain ⟨z,p,hp,he,hn⟩ := scanNat_decompose bits 0 n tail h
    refine ⟨List.replicate p.length false ++ true::p,⟨p,rfl,hn.symm⟩,?_⟩
    simpa [hp,List.append_assoc] using he
  · rintro ⟨code,⟨p,rfl,hp⟩,rfl⟩
    simp only [parseNat,List.append_assoc,List.cons_append,scanNat_zeros,Nat.zero_add]
    rw [readBits_append]
    simp [← hp]

theorem parseNat_consumes (bits : Word) (n : Nat) (tail : Word)
    (h : parseNat bits=some (n,tail)) : tail.length+1≤bits.length := by
  obtain ⟨code,⟨p,hcode,_⟩,rfl⟩ := (parseNat_correct bits n tail).mp h
  simp [hcode]
  omega

/-- Literal canonical rational data before interpreting it in `Rat`. -/
structure RationalCode where
  negative : Bool
  numerator : Nat
  denominatorMinusOne : Nat
deriving DecidableEq, Repr

def RationalCode.Canonical (q : RationalCode) : Prop :=
  Nat.gcd q.numerator (q.denominatorMinusOne+1)=1 ∧
    (q.numerator=0 → q.negative=false)

instance (q : RationalCode) : Decidable q.Canonical := by
  unfold RationalCode.Canonical
  infer_instance

def RationalCode.value (q : RationalCode) : Rat :=
  Rat.ofInt (if q.negative then -(Int.ofNat q.numerator) else Int.ofNat q.numerator) /
    Rat.ofInt (Int.ofNat (q.denominatorMinusOne+1))

def parseRat : Word → Option (RationalCode × Word)
  | [] => none
  | sign::bits => do
      let (n,rest) ← parseNat bits
      let (d,tail) ← parseNat rest
      let q : RationalCode := ⟨sign,n,d⟩
      if q.Canonical then some (q,tail) else none

def readMany {α : Type} (p : Word → Option (α × Word)) : Nat → Word → Option (List α × Word)
  | 0,bits => some ([],bits)
  | n+1,bits => do
      let (a,rest) ← p bits
      let (as,tail) ← readMany p n rest
      some (a::as,tail)

def Consumes {α : Type} (p : Word → Option (α × Word)) (cost : Nat) : Prop :=
  ∀ bits a tail, p bits=some (a,tail) → tail.length+cost≤bits.length

theorem readMany_spec {α : Type} (p : Word → Option (α × Word)) (cost : Nat)
    (hp : Consumes p cost) (n : Nat) (bits : Word) (as : List α) (tail : Word)
    (h : readMany p n bits=some (as,tail)) :
    as.length=n ∧ tail.length+cost*n≤bits.length := by
  induction n generalizing bits as tail with
  | zero =>
      simp only [readMany,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      simp
  | succ n ih =>
      cases hfirst : p bits with
      | none => simp [readMany,hfirst] at h
      | some first =>
          rcases first with ⟨a,rest⟩
          cases hrest : readMany p n rest with
          | none => simp [readMany,hfirst,hrest] at h
          | some result =>
              rcases result with ⟨more,last⟩
              simp [readMany,hfirst,hrest] at h
              obtain ⟨hlen,hcost⟩ := ih rest more last hrest
              have hfirstCost := hp bits a rest hfirst
              rcases h with ⟨rfl,rfl⟩
              constructor
              · simp [hlen]
              · rw [Nat.mul_succ]
                omega

theorem parseRat_spec (bits : Word) (q : RationalCode) (tail : Word)
    (h : parseRat bits=some (q,tail)) : q.Canonical ∧ tail.length+3≤bits.length := by
  cases bits with
  | nil => simp [parseRat] at h
  | cons sign bits =>
      cases hn : parseNat bits with
      | none => simp [parseRat,hn] at h
      | some first =>
          rcases first with ⟨n,rest⟩
          cases hd : parseNat rest with
          | none => simp [parseRat,hn,hd] at h
          | some second =>
              rcases second with ⟨d,last⟩
              by_cases hc : (RationalCode.mk sign n d).Canonical
              · simp [parseRat,hn,hd,hc] at h
                rcases h with ⟨rfl,rfl⟩
                have h1 := parseNat_consumes bits n rest hn
                have h2 := parseNat_consumes rest d last hd
                exact ⟨hc,by simp only [List.length_cons]; omega⟩
              · simp [parseRat,hn,hd,hc] at h

structure VertexCode where
  x : RationalCode
  y : RationalCode
  z : RationalCode
deriving DecidableEq, Repr

structure FaceCode where
  a : Nat
  b : Nat
  c : Nat
  area : RationalCode
deriving DecidableEq, Repr

structure Data where
  vertices : List VertexCode
  faces : List FaceCode
deriving DecidableEq, Repr

def parseVertex (bits : Word) : Option (VertexCode × Word) := do
  let (x,s1) ← parseRat bits
  let (y,s2) ← parseRat s1
  let (z,s3) ← parseRat s2
  some (⟨x,y,z⟩,s3)

def parseFace (bits : Word) : Option (FaceCode × Word) := do
  let (a,s1) ← parseNat bits
  let (b,s2) ← parseNat s1
  let (c,s3) ← parseNat s2
  let (d,s4) ← parseRat s3
  some (⟨a,b,c,d⟩,s4)

theorem parseVertex_consumes : Consumes parseVertex 9 := by
  intro bits v tail h
  unfold parseVertex at h
  obtain ⟨⟨x,s1⟩,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨y,s2⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z,s3⟩,hz,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  have h1 := (parseRat_spec bits x s1 hx).2
  have h2 := (parseRat_spec s1 y s2 hy).2
  have h3 := (parseRat_spec s2 z s3 hz).2
  rcases h with ⟨rfl,rfl⟩
  omega

theorem parseFace_consumes : Consumes parseFace 6 := by
  intro bits f tail h
  unfold parseFace at h
  obtain ⟨⟨a,s1⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b,s2⟩,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c,s3⟩,hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d,s4⟩,hd,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  have h1 := parseNat_consumes bits a s1 ha
  have h2 := parseNat_consumes s1 b s2 hb
  have h3 := parseNat_consumes s2 c s3 hc
  have h4 := (parseRat_spec s3 d s4 hd).2
  rcases h with ⟨rfl,rfl⟩
  omega

def magic : Word := "01000011010101010100111000000001".toList.map (·=='1')

theorem magic_length : magic.length=32 := by decide

def parse (bits : Word) : Option Data := do
  if bits.take 32 = magic then do
    let (nv,s1) ← parseNat (bits.drop 32)
    if nv≤s1.length/9 then do
      let (vs,s2) ← readMany parseVertex nv s1
      let (nf,s3) ← parseNat s2
      if nf≤s3.length/6 then do
        let (fs,s4) ← readMany parseFace nf s3
        if s4=[] then some ⟨vs,fs⟩ else none
      else none
    else none
  else none

/-- Actual successful records have linear size in the literal input word.
The stronger nine/six-bit accounting includes the 32-bit header and two
nonempty natural-number codes. No geometric assumption is used. -/
theorem parse_size_bound (bits : Word) (data : Data) (h : parse bits=some data) :
    34+9*data.vertices.length+6*data.faces.length ≤ bits.length := by
  unfold parse at h
  split at h
  next hm =>
    obtain ⟨⟨nv,s1⟩,hnv,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp at h
    split at h
    next hvbound =>
      obtain ⟨⟨vs,s2⟩,hvs,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨nf,s3⟩,hnf,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp at h
      split at h
      next hfbound =>
        obtain ⟨⟨fs,s4⟩,hfs,h⟩ := Option.bind_eq_some_iff.mp h
        dsimp at h
        split at h
        next ht =>
          cases Option.some.inj h
          have h1 := parseNat_consumes (bits.drop 32) nv s1 hnv
          have h2 := readMany_spec parseVertex 9 parseVertex_consumes nv s1 vs s2 hvs
          have h3 := parseNat_consumes s2 nf s3 hnf
          have h4 := readMany_spec parseFace 6 parseFace_consumes nf s3 fs s4 hfs
          have hmLength := congrArg List.length hm
          simp only [List.length_take,magic_length] at hmLength
          simp only [List.length_drop] at h1
          dsimp
          omega
        next => simp at h
      next => simp at h
    next => simp at h
  next => simp at h

theorem parse_face_bound (bits : Word) (data : Data) (h : parse bits=some data) :
    data.faces.length ≤ bits.length := by
  have := parse_size_bound bits data h
  omega

theorem parse_vertex_bound (bits : Word) (data : Data) (h : parse bits=some data) :
    data.vertices.length ≤ bits.length := by
  have := parse_size_bound bits data h
  omega

theorem truncated_header_rejected (bits : Word) (h : bits.length<32) : parse bits=none := by
  have hn : bits.take 32≠magic := by
    intro he
    have hl := congrArg List.length he
    simp only [List.length_take,magic_length] at hl
    omega
  simp [parse,hn]

end ConvexUnfolding.BinaryTarget

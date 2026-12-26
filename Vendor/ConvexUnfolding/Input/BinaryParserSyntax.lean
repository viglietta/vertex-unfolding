module

public import ConvexUnfolding.Input.BinaryTargetParser

/-!
# Independent literal CUN-v1 grammar and parser refinement

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The syntax relations use Elias-gamma words, canonical signed rational records,
three-coordinate vertices, three indices plus one area per face, and explicit
finite sequencing. They do not invoke the parser or assume its correctness.
The complete grammar contains one exact 32-bit CUN-v1 header, the declared
list lengths and no trailing word. Parser count guards follow from the actual
minimum bit costs of the grammar and therefore impose no extra restriction.
Hull validity, geometric semantics and registered machine runtimes are separate.
-/

@[expose] public section

namespace ConvexUnfolding.BinaryTarget

/-- A literal natural-number token followed by an unconsumed suffix. -/
def NatSyntax (n : Nat) (bits tail : Word) : Prop :=
  ∃ code, NatCode n code ∧ bits=code++tail

/-- A sign bit, canonical numerator and denominator-minus-one gamma tokens. -/
def RatSyntax (q : RationalCode) (bits tail : Word) : Prop :=
  ∃ rest middle, bits=q.negative::rest ∧
    NatSyntax q.numerator rest middle ∧
    NatSyntax q.denominatorMinusOne middle tail ∧ q.Canonical

/-- Exactly three consecutive canonical rational coordinates. -/
def VertexSyntax (v : VertexCode) (bits tail : Word) : Prop :=
  ∃ s1 s2, RatSyntax v.x bits s1 ∧ RatSyntax v.y s1 s2 ∧ RatSyntax v.z s2 tail

/-- Exactly three gamma-coded vertex indices followed by one rational area. -/
def FaceSyntax (f : FaceCode) (bits tail : Word) : Prop :=
  ∃ s1 s2 s3, NatSyntax f.a bits s1 ∧ NatSyntax f.b s1 s2 ∧
    NatSyntax f.c s2 s3 ∧ RatSyntax f.area s3 tail

/-- An independent relational grammar for a finite sequence of item tokens. -/
inductive SequenceSyntax {α : Type} (item : α → Word → Word → Prop) :
    List α → Word → Word → Prop where
  | nil (bits : Word) : SequenceSyntax item [] bits bits
  | cons {a : α} {as : List α} {bits middle tail : Word}
      (head : item a bits middle) (rest : SequenceSyntax item as middle tail) :
      SequenceSyntax item (a::as) bits tail

/-- Full CUN-v1 record grammar, independent of every parser definition.
The two declared counts are exactly the lengths of their literal lists. -/
def CUNSyntax (data : Data) (bits : Word) : Prop :=
  ∃ s0 s1 s2 s3, bits=magic++s0 ∧
    NatSyntax data.vertices.length s0 s1 ∧
    SequenceSyntax VertexSyntax data.vertices s1 s2 ∧
    NatSyntax data.faces.length s2 s3 ∧
    SequenceSyntax FaceSyntax data.faces s3 []

theorem parseNat_iff_syntax (bits : Word) (n : Nat) (tail : Word) :
    parseNat bits=some (n,tail) ↔ NatSyntax n bits tail :=
  parseNat_correct bits n tail

/-- Soundness and completeness of literal canonical rational syntax. -/
theorem parseRat_iff_syntax (bits : Word) (q : RationalCode) (tail : Word) :
    parseRat bits=some (q,tail) ↔ RatSyntax q bits tail := by
  constructor
  · intro h
    cases bits with
    | nil => simp [parseRat] at h
    | cons sign bits =>
      unfold parseRat at h
      obtain ⟨⟨n,middle⟩,hn,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨d,last⟩,hd,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp at h
      by_cases hc : (RationalCode.mk sign n d).Canonical
      · simp only [hc,ite_eq_left,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact ⟨bits,middle,rfl,(parseNat_iff_syntax bits n middle).mp hn,
          (parseNat_iff_syntax middle d last).mp hd,hc⟩
      · simp [hc] at h
  · rintro ⟨rest,middle,rfl,hn,hd,hc⟩
    have hn' := (parseNat_iff_syntax rest q.numerator middle).mpr hn
    have hd' := (parseNat_iff_syntax middle q.denominatorMinusOne tail).mpr hd
    cases q
    simp [parseRat,hn',hd',hc]

/-- Soundness and completeness of literal three-coordinate vertex syntax. -/
theorem parseVertex_iff_syntax (bits : Word) (v : VertexCode) (tail : Word) :
    parseVertex bits=some (v,tail) ↔ VertexSyntax v bits tail := by
  constructor
  · intro h
    unfold parseVertex at h
    obtain ⟨⟨x,s1⟩,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨y,s2⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨z,s3⟩,hz,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨s1,s2,(parseRat_iff_syntax bits x s1).mp hx,
      (parseRat_iff_syntax s1 y s2).mp hy,(parseRat_iff_syntax s2 z s3).mp hz⟩
  · rintro ⟨s1,s2,hx,hy,hz⟩
    have hx' := (parseRat_iff_syntax bits v.x s1).mpr hx
    have hy' := (parseRat_iff_syntax s1 v.y s2).mpr hy
    have hz' := (parseRat_iff_syntax s2 v.z tail).mpr hz
    cases v
    simp [parseVertex,hx',hy',hz']

/-- Soundness and completeness of literal triangular-face record syntax. -/
theorem parseFace_iff_syntax (bits : Word) (f : FaceCode) (tail : Word) :
    parseFace bits=some (f,tail) ↔ FaceSyntax f bits tail := by
  constructor
  · intro h
    unfold parseFace at h
    obtain ⟨⟨a,s1⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b,s2⟩,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c,s3⟩,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨d,s4⟩,hd,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨s1,s2,s3,(parseNat_iff_syntax bits a s1).mp ha,
      (parseNat_iff_syntax s1 b s2).mp hb,(parseNat_iff_syntax s2 c s3).mp hc,
      (parseRat_iff_syntax s3 d s4).mp hd⟩
  · rintro ⟨s1,s2,s3,ha,hb,hc,hd⟩
    have ha' := (parseNat_iff_syntax bits f.a s1).mpr ha
    have hb' := (parseNat_iff_syntax s1 f.b s2).mpr hb
    have hc' := (parseNat_iff_syntax s2 f.c s3).mpr hc
    have hd' := (parseRat_iff_syntax s3 f.area tail).mpr hd
    cases f
    simp [parseFace,ha',hb',hc',hd']

/-- Exact sequencing refinement for the executable count-controlled loop. -/
theorem readMany_iff_syntax {α : Type} (p : Word → Option (α × Word))
    (item : α → Word → Word → Prop)
    (hp : ∀ bits a tail, p bits=some (a,tail) ↔ item a bits tail)
    (n : Nat) (bits : Word) (as : List α) (tail : Word) :
    readMany p n bits=some (as,tail) ↔ as.length=n ∧ SequenceSyntax item as bits tail := by
  constructor
  · intro h
    induction n generalizing bits as tail with
    | zero =>
      simp only [readMany,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨rfl,SequenceSyntax.nil bits⟩
    | succ n ih =>
      unfold readMany at h
      obtain ⟨⟨a,middle⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨more,last⟩,hr,h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      obtain ⟨hlen,hs⟩ := ih middle more last hr
      exact ⟨by simp [hlen],SequenceSyntax.cons ((hp bits a middle).mp ha) hs⟩
  · rintro ⟨hlen,hs⟩
    rw [← hlen]
    clear hlen n
    induction hs with
    | nil bits => rfl
    | @cons a as bits middle tail hhead hrest ih =>
      have hparse := (hp bits a middle).mpr hhead
      simp [readMany,hparse,ih]

/-- Every syntactic vertex sequence pays the parser's nine-bit lower bound. -/
theorem vertex_sequence_consumes (vs : List VertexCode) (bits tail : Word)
    (h : SequenceSyntax VertexSyntax vs bits tail) :
    tail.length+9*vs.length≤bits.length := by
  have hp := (readMany_iff_syntax parseVertex VertexSyntax parseVertex_iff_syntax
    vs.length bits vs tail).mpr ⟨rfl,h⟩
  exact (readMany_spec parseVertex 9 parseVertex_consumes vs.length bits vs tail hp).2

/-- Every syntactic face sequence pays the parser's six-bit lower bound. -/
theorem face_sequence_consumes (fs : List FaceCode) (bits tail : Word)
    (h : SequenceSyntax FaceSyntax fs bits tail) :
    tail.length+6*fs.length≤bits.length := by
  have hp := (readMany_iff_syntax parseFace FaceSyntax parseFace_iff_syntax
    fs.length bits fs tail).mpr ⟨rfl,h⟩
  exact (readMany_spec parseFace 6 parseFace_consumes fs.length bits fs tail hp).2

/-- The vertex-count guard follows from syntax; it rejects no well-formed word. -/
theorem vertex_count_guard (vs : List VertexCode) (bits tail : Word)
    (h : SequenceSyntax VertexSyntax vs bits tail) : vs.length≤bits.length/9 := by
  have hc := vertex_sequence_consumes vs bits tail h
  omega

/-- The face-count guard follows from syntax; it rejects no well-formed word. -/
theorem face_count_guard (fs : List FaceCode) (bits tail : Word)
    (h : SequenceSyntax FaceSyntax fs bits tail) : fs.length≤bits.length/6 := by
  have hc := face_sequence_consumes fs bits tail h
  omega

/-- The actual complete total parser is equivalent to the independent CUN grammar. -/
theorem parse_iff_syntax (bits : Word) (data : Data) :
    parse bits=some data ↔ CUNSyntax data bits := by
  constructor
  · intro h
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
            subst s4
            obtain ⟨hlenV,hvsS⟩ :=
              (readMany_iff_syntax parseVertex VertexSyntax parseVertex_iff_syntax
                nv s1 vs s2).mp hvs
            obtain ⟨hlenF,hfsS⟩ :=
              (readMany_iff_syntax parseFace FaceSyntax parseFace_iff_syntax
                nf s3 fs []).mp hfs
            refine ⟨bits.drop 32,s1,s2,s3,?_,?_,hvsS,?_,hfsS⟩
            · simpa only [hm] using (List.take_append_drop 32 bits).symm
            · simpa only [hlenV] using (parseNat_iff_syntax (bits.drop 32) nv s1).mp hnv
            · simpa only [hlenF] using (parseNat_iff_syntax s2 nf s3).mp hnf
          next => simp at h
        next => simp at h
      next => simp at h
    next => simp at h
  · rintro ⟨s0,s1,s2,s3,rfl,hnv,hvs,hnf,hfs⟩
    have hnv' := (parseNat_iff_syntax s0 data.vertices.length s1).mpr hnv
    have hvs' := (readMany_iff_syntax parseVertex VertexSyntax parseVertex_iff_syntax
      data.vertices.length s1 data.vertices s2).mpr ⟨rfl,hvs⟩
    have hnf' := (parseNat_iff_syntax s2 data.faces.length s3).mpr hnf
    have hfs' := (readMany_iff_syntax parseFace FaceSyntax parseFace_iff_syntax
      data.faces.length s3 data.faces []).mpr ⟨rfl,hfs⟩
    have hvguard := vertex_count_guard data.vertices s1 s2 hvs
    have hfguard := face_count_guard data.faces s3 [] hfs
    have htake : (magic++s0).take 32=magic := List.take_left' magic_length
    have hdrop : (magic++s0).drop 32=s0 := List.drop_left' magic_length
    cases data
    simp [parse,htake,hdrop,hnv',hvs',hnf',hfs',hvguard,hfguard]

/-- Malformed words are rejected exactly, not merely in one direction. -/
theorem parse_none_iff_no_syntax (bits : Word) :
    parse bits=none ↔ ∀ data, ¬CUNSyntax data bits := by
  constructor
  · intro h data hs
    have hp := (parse_iff_syntax bits data).mpr hs
    rw [h] at hp
    contradiction
  · intro h
    cases hp : parse bits with
    | none => rfl
    | some data => exact False.elim (h data ((parse_iff_syntax bits data).mp hp))

/-- The independent literal grammar determines its data uniquely. -/
theorem syntax_unique (bits : Word) (a b : Data)
    (ha : CUNSyntax a bits) (hb : CUNSyntax b bits) : a=b := by
  have hpa := (parse_iff_syntax bits a).mpr ha
  have hpb := (parse_iff_syntax bits b).mpr hb
  exact Option.some.inj (hpa.symm.trans hpb)

end ConvexUnfolding.BinaryTarget

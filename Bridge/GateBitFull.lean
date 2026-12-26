import Bridge.GateBitScan

namespace Bridge.GateBit
open SingleCut ConvexUnfolding Complexity
open SectionE.RegisteredPairMaps SectionE.RegisteredBooleanWords
open TargetRuntime.BinaryArithmetic

def left (r : Rule) (w : Word) :=
  query r (pairWords (firstWord w) (firstWord (secondWord w)))

def right (r : Rule) (w : Word) :=
  query r (pairWords (firstWord w) (secondWord (secondWord w)))

theorem left_poly (r : Rule) : PolyTime (left r) :=
  polyTime_comp (g := query r) (poly r) (pairWith_polyTime firstWord _ firstWord_polyTime
    (polyTime_comp (g := firstWord) firstWord_polyTime secondWord_polyTime))

theorem right_poly (r : Rule) : PolyTime (right r) :=
  polyTime_comp (g := query r) (poly r) (pairWith_polyTime firstWord _ firstWord_polyTime
    (polyTime_comp (g := secondWord) secondWord_polyTime secondWord_polyTime))

def full (r : Rule) :=
  combine (· && ·) (combine (· && ·) (left r) (right r)) (fun w => Scan.word (secondWord w))

theorem full_poly (r : Rule) : PolyTime (full r) :=
  combine_polyTime _ _ _ (combine_polyTime _ _ _ (left_poly r) (right_poly r))
    (polyTime_comp (g := Scan.word) Scan.poly secondWord_polyTime)

theorem full_spec (r : Rule) (bits a b : Word) :
    full r (Binary.encode bits a b) = [ExchangeScan.check r bits a b] := by
  simp only [full,combine_spec,Binary.encode,left,right,firstWord_pair,secondWord_pair,spec,
    Scan.spec,List.headD_cons,ExchangeScan.check]

theorem malformed (r : Rule) {w : Word} (bad : Binary.unpack w = none) :
    full r w = [false] := by
  have no : StackPair.decodePair (secondWord w) = none := by
    cases h : StackPair.decodePair w with
    | none => rw [(projections_malformed w h).2]; rfl
    | some p =>
      obtain ⟨u,v⟩ := p
      rw [(StackPair.decodePair_eq_some_iff _ _ _).mp h,secondWord_pair]
      cases g : StackPair.decodePair v with
      | none => rfl
      | some p => simp [Binary.unpack,h,g] at bad
  simp only [full,combine_spec,Scan.word,PairArithmetic.wordFunction,no,List.headD_nil,
    Bool.and_false]

theorem accepted (r : Rule) (w : Word) :
    full r w = [true] ↔
    ∃ bits a b, w = Binary.encode bits a b ∧
      a.length = Wire.Width bits ∧ b.length = Wire.Width bits ∧
      Masks.Step (Wire.test r bits) (Binary.cuts (Wire.Width bits) a)
        (Binary.cuts (Wire.Width bits) b) := by
  constructor
  · intro ok
    cases h : Binary.unpack w with
    | none => simp [malformed r h] at ok
    | some p =>
      obtain ⟨bits,a,b⟩ := p
      refine ⟨bits,a,b,Binary.exact_input h,(ExchangeScan.total _ _ _ _).mp ?_⟩
      rw [Binary.exact_input h,full_spec] at ok
      exact (List.cons.inj ok).1
  · rintro ⟨bits,a,b,rfl,good⟩
    rw [full_spec,(ExchangeScan.total _ _ _ _).mpr good]

theorem full_edge (r : Rule) (bits : Word) (a b : Masks.Mask (Wire.Width bits)) :
    full r (Binary.encode bits (hinges a) (hinges b)) = [Masks.edge (Wire.test r bits) a b] := by
  rw [full_spec,ExchangeScan.on_words _ _ _ _ (hingeCount _) (hingeCount _),
    Binary.read,Binary.read]

theorem full_program (r : Rule) : Nonempty (Routine (full r)) := routine (full_poly r)

end Bridge.GateBit

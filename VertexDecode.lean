import VertexMachine.Parse

namespace VertexMachine.Syntax
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredIteration
open VertexDecision ETR
open VertexDecision.Binary (pack)
open Bloom.Search.Binary (count)
noncomputable section
set_option maxRecDepth 4096
set_option Elab.async false

variable {A X : Type} {w f : A → Word} {e : X → Word}

def nat (v : Word) := (raw v).1

theorem nat_ok (n : ℕ) (t : Word) : nat (Binary.number n ++ t) = n := by
  rw [nat,read_eq]

def int (v : Word) : ℤ := if v.headD false then -(nat v.tail : ℤ) else (nat v.tail : ℤ)

theorem int_ok (z : ℤ) (t : Word) : int (Binary.integer z ++ t) = z := by
  simp only [int,Binary.integer,List.cons_append,List.headD_cons,List.tail_cons,
    nat_ok,decide_eq_true_eq]
  split <;> omega

def xyz (v : Word) : Point := (int v,int (skipZ.run v),int (skipZ.run (skipZ.run v)))

theorem xyz_ok (p : Point) (t : Word) : xyz (Binary.point p ++ t) = p := by
  simp only [xyz,Binary.point,List.append_assoc,int_ok,skipZ.spec]

theorem rat_time (h : Fast w f) : Qval w (fun x => (nat (f x) : ℚ)) :=
  (h.numBits.call Bridge.Emit.Q.cast_poly).change fun x => by
    simp only [Bridge.Emit.Q.cast_spec,nat,raw,bits_number]

theorem nat_time (h : Fast w f) : Fast w fun x => Binary.number (nat (f x)) := by
  apply emitN
  have p := rat_time h
  refine ((p.call secondWord_polyTime).call firstWord_polyTime).change fun x => ?_
  simp [ratWord,SectionE.SignedRationalNormalization.encode]

theorem int_time (h : Fast w f) : Fast w fun x => Binary.integer (int (f x)) := by
  apply emitInt
  have p := rat_time h.tail
  have s := subQ (a:=fun _ => 0) (Fast.const _) p
  refine (h.sign.branch s p).change fun x => ?_
  simp only [int]
  split <;> simp

theorem xyz_time (h : Fast w f) : Fast w fun x => Binary.point (xyz (f x)) := by
  have p := h.call skipZ.short.time
  exact ((int_time h).cat (int_time p)).cat (int_time (p.call skipZ.short.time))

def many (s : Skip e) (r : Word → X) (v : Word) : List X :=
  (List.finRange (count v)).map (fun i => r (iter s.run i.val (unhead v)))

theorem many_ok (s : Skip e) (r : Word → X) (p : ∀ x t, r (e x ++ t) = x)
    (xs : List X) (t : Word) : many s r (pack e xs ++ t) = xs := by
  have hc (n : ℕ) (a : Word) : count (Binary.unary n ++ a) = n :=
    Bloom.Search.Binary.count_unary _ _
  rw [many,pack,List.append_assoc,hc,unhead_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.finRange_succ,List.map_cons,List.map_map,
      Function.comp_def,List.flatMap_cons,List.append_assoc,Fin.val_zero,Fin.val_succ,
      iter_zero,iter_succ,s.spec,p,ih]

theorem many_time (s : Skip e) (r : Word → X)
    (p : ∀ {B : Type} {b g : B → Word}, Fast b g → Fast b (fun x => e (r (g x))))
    (h : Fast w f) : Fast w (fun x => pack e (many s r (f x))) := by
  let m x := count (f x)
  have q := ((unhead_fast h).lift m).iter s.short (idx w m)
  apply (h.tally.code.cat (loop h.tally (p q))).change
  intro u
  simp only [pack,many,List.length_map,List.length_finRange,List.flatMap_map]
  rfl

def rows := many skipN.list (many skipN nat)
def decode (s : Word) : Table :=
  ⟨many skipP xyz s,rows (skipP.list.run s)⟩

theorem decode_ok (x : Table) : decode (Binary.table x) = x := by
  have a := many_ok skipP _ xyz_ok x.coordinates (pack (pack Binary.number) x.rows)
  have b := many_ok skipN.list _ (many_ok skipN _ nat_ok) x.rows []
  rw [List.append_nil] at b
  simp only [decode,Binary.table,a,skipP.list.spec,rows,b]

theorem reencode : Fast id (fun w : Word => Binary.table (decode w)) := by
  have h := Fast.self (id : Word → Word)
  exact (many_time skipP xyz xyz_time h).cat
    (many_time skipN.list _ (many_time skipN _ nat_time) (h.call skipP.list.short.time))

end
end VertexMachine.Syntax

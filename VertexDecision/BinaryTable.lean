import VertexDecision.Binary

namespace VertexDecision.Binary
open ETR RealSystem.Circuit

variable {X Y : Type}

def pack (e : X → Word) (l : List X) := unary l.length ++ l.flatMap e

def repeatRead (r : Reader X) : ℕ → Reader (List X)
  | 0, w => some ([],w)
  | n+1, w => (r w).bind fun t => (repeatRead r n t.2).map fun u => (t.1::u.1,u.2)

def unpack (r : Reader X) : Reader (List X) := fun w =>
  (count w).bind fun t => repeatRead r t.1 t.2

theorem list_ok {r : Reader X} {e : X → Word}
    (eq : ∀ x w, r (e x ++ w) = some (x,w)) (l : List X) (w : Word) :
    unpack r (pack e l ++ w) = some (l,w) := by
  simp only [pack,unpack,List.append_assoc,count_ok,Option.bind_some]
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,repeatRead,eq,
      Option.bind_some,ih,Option.map_some]

def point (p : Point) := integer p.1 ++ integer p.2.1 ++ integer p.2.2

def readPoint : Reader Point := fun w =>
  (readInt w).bind fun x => (readInt x.2).bind fun y =>
    (readInt y.2).map fun z => ((x.1,y.1,z.1),z.2)

theorem point_ok (p : Point) (w : Word) : readPoint (point p ++ w) = some (p,w) := by
  simp only [readPoint,point,List.append_assoc,int_ok,Option.bind_some,Option.map_some]

def table (a : Table) := pack point a.coordinates ++ pack (pack number) a.rows

def readTable : Reader Table := fun w =>
  (unpack readPoint w).bind fun p =>
    (unpack (unpack readNumber) p.2).map fun r => (⟨p.1,r.1⟩,r.2)

theorem table_ok (a : Table) (w : Word) : readTable (table a ++ w) = some (a,w) := by
  simp only [readTable,table,List.append_assoc,list_ok point_ok,Option.bind_some,
    list_ok (list_ok number_ok),Option.map_some]

theorem pack_length (e : X → Word) (xs : List X) :
    (pack e xs).length = xs.length + 1 + (xs.map fun x => (e x).length).sum := by
  simp [pack,unary,List.length_flatMap]
  omega

theorem point_length (p : Point) : (point p).length = 2*Table.pointCost p := by
  simp only [point,List.length_append,integer_length,Table.pointCost]
  omega

theorem row_length (r : List ℕ) :
    Table.rowCost r ≤ (pack number r).length ∧
    (pack number r).length ≤ 4*Table.rowCost r := by
  rw [pack_length]
  induction r with
  | nil => decide
  | cons x xs ih =>
    simp only [Table.rowCost,List.length_cons,List.map_cons,List.sum_cons,number_length] at *
    omega

theorem table_length (a : Table) : a.size ≤ (table a).length ∧ (table a).length ≤ 4*a.size := by
  have p (xs : List Point) :
      (xs.map fun x => (point x).length).sum = 2*(xs.map Table.pointCost).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,mul_add,point_length]
  have r (xs : List (List ℕ)) :
      (xs.map Table.rowCost).sum ≤ (xs.map fun x => (pack number x).length).sum ∧
      (xs.map fun x => (pack number x).length).sum ≤ 4*(xs.map Table.rowCost).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      have h := row_length x
      omega
  rw [table,List.length_append,pack_length,pack_length,p,Table.size]
  have h := r a.rows
  omega

end VertexDecision.Binary

import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_3410

abbrev Bits := List Bool
def header (n : Nat) : Bits := List.replicate n true ++ [false]
def rows (rs : List (Bool × Nat)) : Bits := rs.flatMap (fun p => [p.1] ++ header p.2)
def takeHead (s : Bits) := (s.takeWhile id).length
def stripHead (s : Bits) := (s.dropWhile id).tail
def unrow (s : Bits) (i : Nat) : Bits := (fun z : Bits => stripHead z.tail)^[i] s

lemma header_take (n : Nat) (s : Bits) : takeHead (header n ++ s) = n := by
  simp [takeHead,header,List.append_assoc]
lemma header_strip (n : Nat) (s : Bits) : stripHead (header n ++ s) = s := by
  simp [stripHead,header,List.append_assoc]

theorem index_rows (rs : List (Bool × Nat)) (i : Nat) : unrow (rows rs) i = rows (rs.drop i) := by
  induction i generalizing rs with
  | zero => simp [unrow]
  | succ i ih =>
    rw [unrow,Function.iterate_succ_apply]
    cases rs with
    | nil => simpa [rows,stripHead,unrow] using ih []
    | cons p ps =>
      have h : stripHead (rows (p :: ps)).tail = rows ps := by
        change stripHead (header p.2 ++ rows ps) = rows ps
        exact header_strip _ _
      rw [h]
      exact ih ps

def readFirst (s : Bits) : Option (Bool × Nat) := s.head?.map (fun b => (b,takeHead s.tail))

theorem read_rows (rs : List (Bool × Nat)) (i : Nat) :
    readFirst (unrow (rows rs) i) = rs[i]? := by
  rw [index_rows]
  have h : ∀ xs : List (Bool × Nat), readFirst (rows xs) = xs.head? := by
    intro xs
    cases xs with
    | nil => rfl
    | cons p ps =>
      change some (p.1,takeHead (header p.2 ++ rows ps)) = some p
      rw [header_take]
  rw [h]
  simp

theorem parse_inj {n t n' t' : Nat} {rs ss : List (Bool × Nat)}
    (h : header n ++ header t ++ rows rs = header n' ++ header t' ++ rows ss) :
    n=n' ∧ t=t' ∧ rs=ss := by
  simp only [List.append_assoc] at h
  have H := congrArg takeHead h
  simp only [header_take] at H
  have h' := congrArg stripHead h
  simp only [header_strip] at h'
  have T := congrArg takeHead h'
  simp only [header_take] at T
  have r := congrArg stripHead h'
  simp only [header_strip] at r
  refine ⟨H,T,?_⟩
  apply List.ext_getElem?
  intro i
  rw [←read_rows rs i,←read_rows ss i,r]

end PEqualNP.Outside.L_lib_3410

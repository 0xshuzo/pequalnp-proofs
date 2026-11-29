import PEqualNP.Defs
namespace TripleRoot9829
abbrev V := Fin 24
abbrev X := V → Bool
def goal (x : X) : Bool := (x 0 && x 15) || (x 0 && x 21) || (x 0 && x 23) || (x 1 && x 16) || (x 1 && x 22) || (x 2 && x 13) || (x 2 && x 17) || (x 2 && x 23) || (x 3 && x 13) || (x 3 && x 14) || (x 3 && x 18) || (x 4 && x 14) || (x 4 && x 15) || (x 4 && x 19) || (x 5 && x 13) || (x 5 && x 15) || (x 5 && x 16) || (x 5 && x 20) || (x 6 && x 14) || (x 6 && x 16) || (x 6 && x 17) || (x 6 && x 21) || (x 7 && x 15) || (x 7 && x 17) || (x 7 && x 18) || (x 7 && x 22) || (x 8 && x 16) || (x 8 && x 18) || (x 8 && x 19) || (x 8 && x 23) || (x 9 && x 17) || (x 9 && x 19) || (x 9 && x 20) || (x 10 && x 18) || (x 10 && x 20) || (x 10 && x 21) || (x 11 && x 13) || (x 11 && x 19) || (x 11 && x 21) || (x 11 && x 22) || (x 12 && x 14) || (x 12 && x 20) || (x 12 && x 22) || (x 12 && x 23)
def high (r : X) (i : V) : X := fun j => if j=i then true else r j
def misses (a : X → Bool) (i : V) : Prop := ∀ r, a (high r i) = a r
def sample (s : Fin 9) : X := fun i => ([112128, 1703947, 6439200, 9701458, 4980837, 607365, 2110354, 334357, 4204369] : List Nat)[s.val]!.testBit i.val
def absent (s : Fin 9) (i : V) : Bool := !sample s i
def special (i j k : V) : Bool := (i == 1 && j == 16 && k == 22) || (i == 1 && j == 22 && k == 16) || (i == 16 && j == 1 && k == 22) || (i == 16 && j == 22 && k == 1) || (i == 22 && j == 1 && k == 16) || (i == 22 && j == 16 && k == 1)
def shared (i j k : V) : Bool :=
  (List.finRange 9).any (fun s => absent s i && absent s j && absent s k)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem sem0 : ∀ i : V, absent 0 i = true → goal (sample 0) = false ∧ goal (high (sample 0) i) = true := by decide +kernel
theorem sem1 : ∀ i : V, absent 1 i = true → goal (sample 1) = false ∧ goal (high (sample 1) i) = true := by decide +kernel
theorem sem2 : ∀ i : V, absent 2 i = true → goal (sample 2) = false ∧ goal (high (sample 2) i) = true := by decide +kernel
theorem sem3 : ∀ i : V, absent 3 i = true → goal (sample 3) = false ∧ goal (high (sample 3) i) = true := by decide +kernel
theorem sem4 : ∀ i : V, absent 4 i = true → goal (sample 4) = false ∧ goal (high (sample 4) i) = true := by decide +kernel
theorem sem5 : ∀ i : V, absent 5 i = true → goal (sample 5) = false ∧ goal (high (sample 5) i) = true := by decide +kernel
theorem sem6 : ∀ i : V, absent 6 i = true → goal (sample 6) = false ∧ goal (high (sample 6) i) = true := by decide +kernel
theorem sem7 : ∀ i : V, absent 7 i = true → goal (sample 7) = false ∧ goal (high (sample 7) i) = true := by decide +kernel
theorem sem8 : ∀ i : V, absent 8 i = true → goal (sample 8) = false ∧ goal (high (sample 8) i) = true := by decide +kernel
theorem sem (s : Fin 9) : ∀ i : V, absent s i = true → goal (sample s) = false ∧ goal (high (sample s) i) = true := by
  fin_cases s <;> first | exact sem0 | exact sem1 | exact sem2 | exact sem3 | exact sem4 | exact sem5 | exact sem6 | exact sem7 | exact sem8
theorem census0 : ∀ j k : V, (special 0 j k || shared 0 j k) = true := by decide +kernel
theorem census1 : ∀ j k : V, (special 1 j k || shared 1 j k) = true := by decide +kernel
theorem census2 : ∀ j k : V, (special 2 j k || shared 2 j k) = true := by decide +kernel
theorem census3 : ∀ j k : V, (special 3 j k || shared 3 j k) = true := by decide +kernel
theorem census4 : ∀ j k : V, (special 4 j k || shared 4 j k) = true := by decide +kernel
theorem census5 : ∀ j k : V, (special 5 j k || shared 5 j k) = true := by decide +kernel
theorem census6 : ∀ j k : V, (special 6 j k || shared 6 j k) = true := by decide +kernel
theorem census7 : ∀ j k : V, (special 7 j k || shared 7 j k) = true := by decide +kernel
theorem census8 : ∀ j k : V, (special 8 j k || shared 8 j k) = true := by decide +kernel
theorem census9 : ∀ j k : V, (special 9 j k || shared 9 j k) = true := by decide +kernel
theorem census10 : ∀ j k : V, (special 10 j k || shared 10 j k) = true := by decide +kernel
theorem census11 : ∀ j k : V, (special 11 j k || shared 11 j k) = true := by decide +kernel
theorem census12 : ∀ j k : V, (special 12 j k || shared 12 j k) = true := by decide +kernel
theorem census13 : ∀ j k : V, (special 13 j k || shared 13 j k) = true := by decide +kernel
theorem census14 : ∀ j k : V, (special 14 j k || shared 14 j k) = true := by decide +kernel
theorem census15 : ∀ j k : V, (special 15 j k || shared 15 j k) = true := by decide +kernel
theorem census16 : ∀ j k : V, (special 16 j k || shared 16 j k) = true := by decide +kernel
theorem census17 : ∀ j k : V, (special 17 j k || shared 17 j k) = true := by decide +kernel
theorem census18 : ∀ j k : V, (special 18 j k || shared 18 j k) = true := by decide +kernel
theorem census19 : ∀ j k : V, (special 19 j k || shared 19 j k) = true := by decide +kernel
theorem census20 : ∀ j k : V, (special 20 j k || shared 20 j k) = true := by decide +kernel
theorem census21 : ∀ j k : V, (special 21 j k || shared 21 j k) = true := by decide +kernel
theorem census22 : ∀ j k : V, (special 22 j k || shared 22 j k) = true := by decide +kernel
theorem census23 : ∀ j k : V, (special 23 j k || shared 23 j k) = true := by decide +kernel
theorem census (i : V) : ∀ j k : V, (special i j k || shared i j k) = true := by
  fin_cases i <;> first | exact census0 | exact census1 | exact census2 | exact census3 | exact census4 | exact census5 | exact census6 | exact census7 | exact census8 | exact census9 | exact census10 | exact census11 | exact census12 | exact census13 | exact census14 | exact census15 | exact census16 | exact census17 | exact census18 | exact census19 | exact census20 | exact census21 | exact census22 | exact census23

theorem classify {a b c : X → Bool}
    (correct : ∀ r, (a r && b r && c r) = goal r)
    {i j k : V} (mi : misses a i) (mj : misses b j) (mk : misses c k) :
    special i j k = true := by
  have allCases := census i j k
  cases e : special i j k with
  | true => rfl
  | false =>
    have hh : shared i j k = true := by simpa [e] using allCases
    obtain ⟨s,_,hs⟩ := List.any_eq_true.mp hh
    have sep : (absent s i && absent s j && absent s k) = true := hs
    have ti : absent s i = true := by cases h : absent s i <;> simp_all
    have tj : absent s j = true := by cases h : absent s j <;> simp_all
    have tk : absent s k = true := by cases h : absent s k <;> simp_all
    have ⟨off,vi⟩ := sem s i ti
    have vj := (sem s j tj).2
    have vk := (sem s k tk).2
    have ai := correct (high (sample s) i)
    have bj := correct (high (sample s) j)
    have ck := correct (high (sample s) k)
    have orig := correct (sample s)
    rw [mi,vi] at ai
    rw [mj,vj] at bj
    rw [mk,vk] at ck
    rw [off] at orig
    cases a (sample s) <;> cases b (sample s) <;> cases c (sample s) <;> simp_all
end TripleRoot9829

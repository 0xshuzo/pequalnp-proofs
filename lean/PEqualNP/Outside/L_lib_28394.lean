import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_28394_aux
abbrev Clause := Finset (ℕ × Bool)

def derive (F : List Clause) (w : ℕ) (C : Clause) : Prop :=
  ∀ R : Clause → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Clause) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def formula (N : List (List ℕ)) (s t : ℕ) : List Clause :=
  ([{(s, true)}, {(t, false)}] : List Clause) ++
    (List.range N.length).map (fun w => insert (w, false)
      ((N.getD w []).toFinset.image (fun y => (y, true)))) ++
    (List.range N.length).map (fun w => insert (w, true)
      ((N.getD w []).toFinset.image (fun y => (y, false))))

def ring (k m : ℕ) : List (List ℕ) :=
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

def encodeLit (l : ℕ × Bool) : ℕ := 2 * l.1 + if l.2 then 0 else 1
def decodeLit (n : ℕ) : ℕ × Bool := (n / 2, n % 2 == 0)

theorem decode_encode (l : ℕ × Bool) : decodeLit (encodeLit l) = l := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [encodeLit, decodeLit, show 2 * v / 2 = v by omega,
    show (2 * v + 1) / 2 = v by omega, show (2 * v) % 2 = 0 by omega,
    show (2 * v + 1) % 2 = 1 by omega]

theorem encode_decode (n : ℕ) : encodeLit (decodeLit n) = n := by
  unfold encodeLit decodeLit
  simp only [beq_iff_eq]
  split <;> omega

def litEquiv : (ℕ × Bool) ≃ ℕ :=
  ⟨encodeLit, decodeLit, decode_encode, encode_decode⟩

def toCodes (C : Clause) : Finset ℕ := C.map litEquiv.toEmbedding
def ofCodes (xs : List ℕ) : Clause := xs.toFinset.map litEquiv.symm.toEmbedding

theorem code_mem (C : Clause) (l : ℕ × Bool) :
    encodeLit l ∈ toCodes C ↔ l ∈ C := by
  change litEquiv.toEmbedding l ∈ C.map litEquiv.toEmbedding ↔ _
  simp

theorem decode_mem (C : Clause) (n : ℕ) :
    n ∈ toCodes C ↔ decodeLit n ∈ C := by
  simpa only [encode_decode] using code_mem C (decodeLit n)

theorem codes_of (xs : List ℕ) : toCodes (ofCodes xs) = xs.toFinset := by
  ext n
  rw [decode_mem]
  change litEquiv.symm.toEmbedding n ∈ xs.toFinset.map litEquiv.symm.toEmbedding ↔ _
  simp

theorem codes_card (C : Clause) : (toCodes C).card = C.card := Finset.card_map _

def resolvent (A B : Clause) (x : ℕ) : Clause :=
  A.erase (x, true) ∪ B.erase (x, false)

def clean (C : Clause) : Prop := ¬ ∃ y : ℕ, (y, true) ∈ C ∧ (y, false) ∈ C

def codeFlip (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

theorem flip_encode (v : ℕ) (s : Bool) :
    codeFlip (encodeLit (v,s)) = encodeLit (v,!s) := by
  cases s <;> simp [codeFlip, encodeLit, show (2 * v) % 2 = 0 by omega,
    show (2 * v + 1) % 2 = 1 by omega]

theorem code_resolvent (A B : Clause) (x : ℕ) :
    toCodes (resolvent A B x) = (toCodes A).erase (2*x) ∪ (toCodes B).erase (2*x+1) := by
  ext n
  rw [decode_mem, resolvent, Finset.mem_union, Finset.mem_union, Finset.mem_erase, Finset.mem_erase,
    Finset.mem_erase, Finset.mem_erase, decode_mem, decode_mem]
  have e (s : Bool) : decodeLit n = (x,s) ↔ n = encodeLit (x,s) := by
    constructor
    · intro h
      exact (encode_decode n).symm.trans (congrArg encodeLit h)
    · intro h
      rw [h, decode_encode]
  have et : decodeLit n ≠ (x,true) ↔ n ≠ 2*x := not_congr (e true)
  have ef : decodeLit n ≠ (x,false) ↔ n ≠ 2*x+1 := not_congr (e false)
  simp only [et, ef]

def cleanCheck (xs : List ℕ) : Bool :=
  xs.all (fun l => !(xs.contains (codeFlip l)))

theorem cleanCheck_spec (xs : List ℕ) : cleanCheck xs = true ↔ clean (ofCodes xs) := by
  have member (l : ℕ × Bool) : l ∈ ofCodes xs ↔ encodeLit l ∈ xs := by
    rw [← code_mem (ofCodes xs) l, codes_of, List.mem_toFinset]
  constructor
  · intro h
    rintro ⟨y, a, b⟩
    have m := List.all_eq_true.mp h _ ((member _).mp a)
    rw [flip_encode] at m
    change (!xs.contains (encodeLit (y, false))) = true at m
    rw [List.contains_iff_mem.mpr ((member _).mp b)] at m
    cases m
  · intro h
    apply List.all_eq_true.mpr
    intro l hl
    cases hDec : decodeLit l with
    | mk v b =>
      have z : encodeLit (v,b) = l := by rw [← hDec, encode_decode]
      change (!xs.contains (codeFlip l)) = true
      rw [← z, flip_encode]
      cases hp : xs.contains (encodeLit (v,!b))
      · rfl
      · exfalso
        have h1 := (member (v,b)).mpr (z.symm ▸ hl)
        have h2 := (member (v,!b)).mpr (List.contains_iff_mem.mp hp)
        cases b
        · exact h ⟨v, h2, h1⟩
        · exact h ⟨v, h1, h2⟩

def remove (l : ℕ) (xs : List ℕ) : List ℕ := xs.filter (fun n => n != l)

theorem remove_spec (l : ℕ) (xs : List ℕ) :
    (remove l xs).toFinset = xs.toFinset.erase l := by
  ext v
  simp [remove, and_comm]

def join (x : ℕ) (A B : List ℕ) : List ℕ := (remove (2*x) A ++ remove (2*x+1) B).dedup

theorem join_spec (x : ℕ) (A B : List ℕ) :
    ofCodes (join x A B) = resolvent (ofCodes A) (ofCodes B) x := by
  apply Finset.map_injective litEquiv.toEmbedding
  change toCodes _ = toCodes _
  rw [code_resolvent, codes_of, codes_of, codes_of]
  simp only [join, List.toFinset_dedup, List.toFinset_append, remove_spec]

theorem join_card (x : ℕ) (A B : List ℕ) :
    (ofCodes (join x A B)).card = (join x A B).length := by
  rw [ofCodes, Finset.card_map]
  exact List.toFinset_card_of_nodup (List.nodup_dedup _)

-- Positive resolution certificates.
theorem initialRow (F : List (List ℕ)) (w i : ℕ) (hi : i < F.length) :
    derive (F.map ofCodes) w (ofCodes (F.getD i [])) := by
  intro R seed _
  apply seed
  exact List.mem_map.mpr ⟨_,by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi,rfl⟩

def stepCheck (w x : ℕ) (A B C : List ℕ) : Bool :=
  let D := join x A B
  (A.contains (2*x) && B.contains (2*x+1)) &&
    (cleanCheck D && decide (D.length ≤ w)) &&
    decide (D = C)

theorem checkedStep {F : List Clause} {w x : ℕ} {A B C : List ℕ}
    (pa : derive F w (ofCodes A)) (pb : derive F w (ofCodes B))
    (test : stepCheck w x A B C = true) :
    derive F w (ofCodes C) := by
  intro R init close
  unfold stepCheck at test
  simp only [Bool.and_eq_true, decide_eq_true_eq] at test
  have ac : (x,true) ∈ ofCodes A := by
    rw [← code_mem (ofCodes A) (x,true), codes_of, List.mem_toFinset]
    exact List.contains_iff_mem.mp test.1.1.1
  have bc : (x,false) ∈ ofCodes B := by
    rw [← code_mem (ofCodes B) (x,false), codes_of, List.mem_toFinset]
    exact List.contains_iff_mem.mp test.1.1.2
  have eq : ofCodes (join x A B) = ofCodes C := by rw [test.2]
  rw [← eq, join_spec]
  apply close (ofCodes A) (ofCodes B) x (pa R init close) (pb R init close) ac bc
  · change clean (resolvent (ofCodes A) (ofCodes B) x)
    rw [← join_spec]
    exact (cleanCheck_spec _).mp test.1.2.1
  · change (resolvent (ofCodes A) (ofCodes B) x).card ≤ w
    rw [← join_spec, join_card]
    exact test.1.2.2


set_option maxRecDepth 12000 in
def fact0BasePart0 : List (List ℕ) := [
  [0], [3], [1, 2, 32], [3, 4], [5, 6, 36], [7, 8], [9, 10, 40], [11, 12],
  [13, 14, 44], [15, 16], [17, 18, 48], [19, 20], [21, 22, 52], [23, 24], [25, 26, 56], [27, 28],
  [29, 30, 60], [0, 31], [33, 34, 64], [2, 35, 36], [37, 38, 68], [6, 39, 40], [41, 42, 72], [10, 43, 44],
  [45, 46, 76], [14, 47, 48], [49, 50, 80], [18, 51, 52], [53, 54, 84], [22, 55, 56], [57, 58, 88], [26, 59, 60],
  [61, 62, 92], [30, 32, 63], [65, 66, 96], [34, 67, 68], [69, 70, 100], [38, 71, 72], [73, 74, 104], [42, 75, 76],
  [77, 78, 108], [46, 79, 80], [81, 82, 112], [50, 83, 84], [85, 86, 116], [54, 87, 88], [89, 90, 120], [58, 91, 92],
  [93, 94, 124], [62, 64, 95], [97, 98, 128], [66, 99, 100], [101, 102, 132], [70, 103, 104], [105, 106, 136], [74, 107, 108],
  [109, 110, 140], [78, 111, 112], [113, 114, 144], [82, 115, 116], [117, 118, 148], [86, 119, 120], [121, 122, 152], [90, 123, 124],
  [125, 126, 156], [94, 96, 127], [129, 130], [98, 131, 132], [133, 134], [102, 135, 136], [137, 138], [106, 139, 140],
  [141, 142], [110, 143, 144], [145, 146], [114, 147, 148], [149, 150], [118, 151, 152], [153, 154], [122, 155, 156]
]

set_option maxRecDepth 12000 in
def fact0BasePart1 : List (List ℕ) := [
  [157, 158], [126, 128, 159], [0, 3, 33], [2, 5], [4, 7, 37], [6, 9], [8, 11, 41], [10, 13],
  [12, 15, 45], [14, 17], [16, 19, 49], [18, 21], [20, 23, 53], [22, 25], [24, 27, 57], [26, 29],
  [28, 31, 61], [1, 30], [32, 35, 65], [3, 34, 37], [36, 39, 69], [7, 38, 41], [40, 43, 73], [11, 42, 45],
  [44, 47, 77], [15, 46, 49], [48, 51, 81], [19, 50, 53], [52, 55, 85], [23, 54, 57], [56, 59, 89], [27, 58, 61],
  [60, 63, 93], [31, 33, 62], [64, 67, 97], [35, 66, 69], [68, 71, 101], [39, 70, 73], [72, 75, 105], [43, 74, 77],
  [76, 79, 109], [47, 78, 81], [80, 83, 113], [51, 82, 85], [84, 87, 117], [55, 86, 89], [88, 91, 121], [59, 90, 93],
  [92, 95, 125], [63, 65, 94], [96, 99, 129], [67, 98, 101], [100, 103, 133], [71, 102, 105], [104, 107, 137], [75, 106, 109],
  [108, 111, 141], [79, 110, 113], [112, 115, 145], [83, 114, 117], [116, 119, 149], [87, 118, 121], [120, 123, 153], [91, 122, 125],
  [124, 127, 157], [95, 97, 126], [128, 131], [99, 130, 133], [132, 135], [103, 134, 137], [136, 139], [107, 138, 141],
  [140, 143], [111, 142, 145], [144, 147], [115, 146, 149], [148, 151], [119, 150, 153], [152, 155], [123, 154, 157]
]

set_option maxRecDepth 12000 in
def fact0BasePart2 : List (List ℕ) := [
  [156, 159], [127, 129, 158]
]

def fact0Base : List (List ℕ) := fact0BasePart0 ++ fact0BasePart1 ++ fact0BasePart2

set_option maxRecDepth 12000 in
theorem fact0Same : fact0Base.map ofCodes = formula (ring 5 16) 0 1 := by decide +kernel

set_option maxRecDepth 12000 in
theorem fact0BaseLength : fact0Base.length = 162 := by decide +kernel

abbrev fact0D (C : List ℕ) : Prop := derive (fact0Base.map ofCodes) 4 (ofCodes C)

set_option maxRecDepth 8000 in
theorem fact0Input0 : fact0D [0] :=
  initialRow fact0Base 4 0 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input1 : fact0D [3] :=
  initialRow fact0Base 4 1 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input2 : fact0D [1, 2, 32] :=
  initialRow fact0Base 4 2 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input5 : fact0D [7, 8] :=
  initialRow fact0Base 4 5 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input11 : fact0D [19, 20] :=
  initialRow fact0Base 4 11 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input13 : fact0D [23, 24] :=
  initialRow fact0Base 4 13 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input14 : fact0D [25, 26, 56] :=
  initialRow fact0Base 4 14 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input15 : fact0D [27, 28] :=
  initialRow fact0Base 4 15 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input18 : fact0D [33, 34, 64] :=
  initialRow fact0Base 4 18 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input19 : fact0D [2, 35, 36] :=
  initialRow fact0Base 4 19 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input20 : fact0D [37, 38, 68] :=
  initialRow fact0Base 4 20 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input21 : fact0D [6, 39, 40] :=
  initialRow fact0Base 4 21 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input22 : fact0D [41, 42, 72] :=
  initialRow fact0Base 4 22 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input23 : fact0D [10, 43, 44] :=
  initialRow fact0Base 4 23 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input24 : fact0D [45, 46, 76] :=
  initialRow fact0Base 4 24 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input25 : fact0D [14, 47, 48] :=
  initialRow fact0Base 4 25 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input26 : fact0D [49, 50, 80] :=
  initialRow fact0Base 4 26 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input27 : fact0D [18, 51, 52] :=
  initialRow fact0Base 4 27 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input28 : fact0D [53, 54, 84] :=
  initialRow fact0Base 4 28 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input29 : fact0D [22, 55, 56] :=
  initialRow fact0Base 4 29 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input30 : fact0D [57, 58, 88] :=
  initialRow fact0Base 4 30 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input31 : fact0D [26, 59, 60] :=
  initialRow fact0Base 4 31 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input34 : fact0D [65, 66, 96] :=
  initialRow fact0Base 4 34 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input35 : fact0D [34, 67, 68] :=
  initialRow fact0Base 4 35 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input36 : fact0D [69, 70, 100] :=
  initialRow fact0Base 4 36 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input37 : fact0D [38, 71, 72] :=
  initialRow fact0Base 4 37 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input38 : fact0D [73, 74, 104] :=
  initialRow fact0Base 4 38 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input39 : fact0D [42, 75, 76] :=
  initialRow fact0Base 4 39 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input40 : fact0D [77, 78, 108] :=
  initialRow fact0Base 4 40 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input41 : fact0D [46, 79, 80] :=
  initialRow fact0Base 4 41 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input42 : fact0D [81, 82, 112] :=
  initialRow fact0Base 4 42 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input43 : fact0D [50, 83, 84] :=
  initialRow fact0Base 4 43 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input44 : fact0D [85, 86, 116] :=
  initialRow fact0Base 4 44 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input45 : fact0D [54, 87, 88] :=
  initialRow fact0Base 4 45 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input46 : fact0D [89, 90, 120] :=
  initialRow fact0Base 4 46 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input47 : fact0D [58, 91, 92] :=
  initialRow fact0Base 4 47 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input50 : fact0D [97, 98, 128] :=
  initialRow fact0Base 4 50 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input51 : fact0D [66, 99, 100] :=
  initialRow fact0Base 4 51 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input52 : fact0D [101, 102, 132] :=
  initialRow fact0Base 4 52 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input53 : fact0D [70, 103, 104] :=
  initialRow fact0Base 4 53 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input54 : fact0D [105, 106, 136] :=
  initialRow fact0Base 4 54 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input55 : fact0D [74, 107, 108] :=
  initialRow fact0Base 4 55 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input56 : fact0D [109, 110, 140] :=
  initialRow fact0Base 4 56 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input57 : fact0D [78, 111, 112] :=
  initialRow fact0Base 4 57 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input58 : fact0D [113, 114, 144] :=
  initialRow fact0Base 4 58 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input59 : fact0D [82, 115, 116] :=
  initialRow fact0Base 4 59 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input60 : fact0D [117, 118, 148] :=
  initialRow fact0Base 4 60 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input61 : fact0D [86, 119, 120] :=
  initialRow fact0Base 4 61 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input62 : fact0D [121, 122, 152] :=
  initialRow fact0Base 4 62 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input63 : fact0D [90, 123, 124] :=
  initialRow fact0Base 4 63 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input64 : fact0D [125, 126, 156] :=
  initialRow fact0Base 4 64 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input65 : fact0D [94, 96, 127] :=
  initialRow fact0Base 4 65 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input66 : fact0D [129, 130] :=
  initialRow fact0Base 4 66 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input67 : fact0D [98, 131, 132] :=
  initialRow fact0Base 4 67 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input68 : fact0D [133, 134] :=
  initialRow fact0Base 4 68 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input69 : fact0D [102, 135, 136] :=
  initialRow fact0Base 4 69 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input70 : fact0D [137, 138] :=
  initialRow fact0Base 4 70 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input71 : fact0D [106, 139, 140] :=
  initialRow fact0Base 4 71 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input72 : fact0D [141, 142] :=
  initialRow fact0Base 4 72 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input73 : fact0D [110, 143, 144] :=
  initialRow fact0Base 4 73 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input74 : fact0D [145, 146] :=
  initialRow fact0Base 4 74 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input75 : fact0D [114, 147, 148] :=
  initialRow fact0Base 4 75 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input76 : fact0D [149, 150] :=
  initialRow fact0Base 4 76 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input77 : fact0D [118, 151, 152] :=
  initialRow fact0Base 4 77 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input78 : fact0D [153, 154] :=
  initialRow fact0Base 4 78 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input79 : fact0D [122, 155, 156] :=
  initialRow fact0Base 4 79 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input80 : fact0D [157, 158] :=
  initialRow fact0Base 4 80 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input83 : fact0D [2, 5] :=
  initialRow fact0Base 4 83 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input84 : fact0D [4, 7, 37] :=
  initialRow fact0Base 4 84 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input85 : fact0D [6, 9] :=
  initialRow fact0Base 4 85 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input86 : fact0D [8, 11, 41] :=
  initialRow fact0Base 4 86 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input87 : fact0D [10, 13] :=
  initialRow fact0Base 4 87 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input88 : fact0D [12, 15, 45] :=
  initialRow fact0Base 4 88 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input89 : fact0D [14, 17] :=
  initialRow fact0Base 4 89 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input90 : fact0D [16, 19, 49] :=
  initialRow fact0Base 4 90 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input91 : fact0D [18, 21] :=
  initialRow fact0Base 4 91 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input92 : fact0D [20, 23, 53] :=
  initialRow fact0Base 4 92 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input93 : fact0D [22, 25] :=
  initialRow fact0Base 4 93 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input94 : fact0D [24, 27, 57] :=
  initialRow fact0Base 4 94 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input95 : fact0D [26, 29] :=
  initialRow fact0Base 4 95 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input96 : fact0D [28, 31, 61] :=
  initialRow fact0Base 4 96 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input97 : fact0D [1, 30] :=
  initialRow fact0Base 4 97 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input100 : fact0D [36, 39, 69] :=
  initialRow fact0Base 4 100 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input101 : fact0D [7, 38, 41] :=
  initialRow fact0Base 4 101 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input102 : fact0D [40, 43, 73] :=
  initialRow fact0Base 4 102 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input103 : fact0D [11, 42, 45] :=
  initialRow fact0Base 4 103 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input104 : fact0D [44, 47, 77] :=
  initialRow fact0Base 4 104 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input105 : fact0D [15, 46, 49] :=
  initialRow fact0Base 4 105 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input106 : fact0D [48, 51, 81] :=
  initialRow fact0Base 4 106 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input107 : fact0D [19, 50, 53] :=
  initialRow fact0Base 4 107 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input108 : fact0D [52, 55, 85] :=
  initialRow fact0Base 4 108 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input109 : fact0D [23, 54, 57] :=
  initialRow fact0Base 4 109 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input110 : fact0D [56, 59, 89] :=
  initialRow fact0Base 4 110 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input111 : fact0D [27, 58, 61] :=
  initialRow fact0Base 4 111 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input112 : fact0D [60, 63, 93] :=
  initialRow fact0Base 4 112 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input113 : fact0D [31, 33, 62] :=
  initialRow fact0Base 4 113 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input114 : fact0D [64, 67, 97] :=
  initialRow fact0Base 4 114 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input115 : fact0D [35, 66, 69] :=
  initialRow fact0Base 4 115 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input116 : fact0D [68, 71, 101] :=
  initialRow fact0Base 4 116 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input117 : fact0D [39, 70, 73] :=
  initialRow fact0Base 4 117 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input118 : fact0D [72, 75, 105] :=
  initialRow fact0Base 4 118 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input119 : fact0D [43, 74, 77] :=
  initialRow fact0Base 4 119 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input120 : fact0D [76, 79, 109] :=
  initialRow fact0Base 4 120 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input121 : fact0D [47, 78, 81] :=
  initialRow fact0Base 4 121 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input122 : fact0D [80, 83, 113] :=
  initialRow fact0Base 4 122 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input123 : fact0D [51, 82, 85] :=
  initialRow fact0Base 4 123 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input124 : fact0D [84, 87, 117] :=
  initialRow fact0Base 4 124 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input125 : fact0D [55, 86, 89] :=
  initialRow fact0Base 4 125 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input126 : fact0D [88, 91, 121] :=
  initialRow fact0Base 4 126 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input127 : fact0D [59, 90, 93] :=
  initialRow fact0Base 4 127 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input128 : fact0D [92, 95, 125] :=
  initialRow fact0Base 4 128 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input129 : fact0D [63, 65, 94] :=
  initialRow fact0Base 4 129 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input130 : fact0D [96, 99, 129] :=
  initialRow fact0Base 4 130 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input131 : fact0D [67, 98, 101] :=
  initialRow fact0Base 4 131 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input132 : fact0D [100, 103, 133] :=
  initialRow fact0Base 4 132 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input133 : fact0D [71, 102, 105] :=
  initialRow fact0Base 4 133 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input134 : fact0D [104, 107, 137] :=
  initialRow fact0Base 4 134 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input135 : fact0D [75, 106, 109] :=
  initialRow fact0Base 4 135 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input136 : fact0D [108, 111, 141] :=
  initialRow fact0Base 4 136 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input137 : fact0D [79, 110, 113] :=
  initialRow fact0Base 4 137 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input138 : fact0D [112, 115, 145] :=
  initialRow fact0Base 4 138 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input139 : fact0D [83, 114, 117] :=
  initialRow fact0Base 4 139 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input140 : fact0D [116, 119, 149] :=
  initialRow fact0Base 4 140 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input141 : fact0D [87, 118, 121] :=
  initialRow fact0Base 4 141 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input142 : fact0D [120, 123, 153] :=
  initialRow fact0Base 4 142 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input143 : fact0D [91, 122, 125] :=
  initialRow fact0Base 4 143 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input144 : fact0D [124, 127, 157] :=
  initialRow fact0Base 4 144 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input145 : fact0D [95, 97, 126] :=
  initialRow fact0Base 4 145 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input146 : fact0D [128, 131] :=
  initialRow fact0Base 4 146 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input147 : fact0D [99, 130, 133] :=
  initialRow fact0Base 4 147 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input148 : fact0D [132, 135] :=
  initialRow fact0Base 4 148 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input149 : fact0D [103, 134, 137] :=
  initialRow fact0Base 4 149 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input150 : fact0D [136, 139] :=
  initialRow fact0Base 4 150 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input151 : fact0D [107, 138, 141] :=
  initialRow fact0Base 4 151 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input152 : fact0D [140, 143] :=
  initialRow fact0Base 4 152 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input153 : fact0D [111, 142, 145] :=
  initialRow fact0Base 4 153 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input154 : fact0D [144, 147] :=
  initialRow fact0Base 4 154 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input155 : fact0D [115, 146, 149] :=
  initialRow fact0Base 4 155 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input156 : fact0D [148, 151] :=
  initialRow fact0Base 4 156 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input157 : fact0D [119, 150, 153] :=
  initialRow fact0Base 4 157 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input158 : fact0D [152, 155] :=
  initialRow fact0Base 4 158 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input159 : fact0D [123, 154, 157] :=
  initialRow fact0Base 4 159 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input160 : fact0D [156, 159] :=
  initialRow fact0Base 4 160 (by rewrite [fact0BaseLength]; decide)

set_option maxRecDepth 8000 in
theorem fact0Input161 : fact0D [127, 129, 158] :=
  initialRow fact0Base 4 161 (by rewrite [fact0BaseLength]; decide)

theorem fact0Step0 : fact0D [1, 28, 61] :=
  checkedStep (x := 15) (A := [1, 30]) (B := [28, 31, 61]) fact0Input97 fact0Input96 (by decide +kernel)

theorem fact0Step1 : fact0D [28, 61] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 28, 61]) fact0Input0 fact0Step0 (by decide +kernel)

theorem fact0Step2 : fact0D [61, 26] :=
  checkedStep (x := 14) (A := [28, 61]) (B := [26, 29]) fact0Step1 fact0Input95 (by decide +kernel)

theorem fact0Step3 : fact0D [59, 26] :=
  checkedStep (x := 30) (A := [26, 59, 60]) (B := [61, 26]) fact0Input31 fact0Step2 (by decide +kernel)

theorem fact0Step4 : fact0D [59, 24, 57] :=
  checkedStep (x := 13) (A := [59, 26]) (B := [24, 27, 57]) fact0Step3 fact0Input94 (by decide +kernel)

theorem fact0Step5 : fact0D [59, 57, 22] :=
  checkedStep (x := 12) (A := [59, 24, 57]) (B := [22, 25]) fact0Step4 fact0Input93 (by decide +kernel)

theorem fact0Step6 : fact0D [88, 57, 22] :=
  checkedStep (x := 29) (A := [57, 58, 88]) (B := [59, 57, 22]) fact0Input30 fact0Step5 (by decide +kernel)

theorem fact0Step7 : fact0D [55, 88, 22] :=
  checkedStep (x := 28) (A := [22, 55, 56]) (B := [88, 57, 22]) fact0Input29 fact0Step6 (by decide +kernel)

theorem fact0Step8 : fact0D [30] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 30]) fact0Input0 fact0Input97 (by decide +kernel)

theorem fact0Step9 : fact0D [28, 61] :=
  checkedStep (x := 15) (A := [30]) (B := [28, 31, 61]) fact0Step8 fact0Input96 (by decide +kernel)

theorem fact0Step10 : fact0D [61, 26] :=
  checkedStep (x := 14) (A := [28, 61]) (B := [26, 29]) fact0Step9 fact0Input95 (by decide +kernel)

theorem fact0Step11 : fact0D [59, 26] :=
  checkedStep (x := 30) (A := [26, 59, 60]) (B := [61, 26]) fact0Input31 fact0Step10 (by decide +kernel)

theorem fact0Step12 : fact0D [23, 53, 18] :=
  checkedStep (x := 10) (A := [20, 23, 53]) (B := [18, 21]) fact0Input92 fact0Input91 (by decide +kernel)

theorem fact0Step13 : fact0D [51, 23, 18] :=
  checkedStep (x := 26) (A := [18, 51, 52]) (B := [23, 53, 18]) fact0Input27 fact0Step12 (by decide +kernel)

theorem fact0Step14 : fact0D [63, 93, 28, 31] :=
  checkedStep (x := 30) (A := [60, 63, 93]) (B := [28, 31, 61]) fact0Input112 fact0Input96 (by decide +kernel)

theorem fact0Step15 : fact0D [33, 93, 28, 31] :=
  checkedStep (x := 31) (A := [31, 33, 62]) (B := [63, 93, 28, 31]) fact0Input113 fact0Step14 (by decide +kernel)

theorem fact0Step16 : fact0D [1, 33, 93, 28] :=
  checkedStep (x := 15) (A := [1, 30]) (B := [33, 93, 28, 31]) fact0Input97 fact0Step15 (by decide +kernel)

theorem fact0Step17 : fact0D [33, 93, 28] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 33, 93, 28]) fact0Input0 fact0Step16 (by decide +kernel)

theorem fact0Step18 : fact0D [33, 93, 26] :=
  checkedStep (x := 14) (A := [33, 93, 28]) (B := [26, 29]) fact0Step17 fact0Input95 (by decide +kernel)

theorem fact0Step19 : fact0D [58, 91, 33, 26] :=
  checkedStep (x := 46) (A := [58, 91, 92]) (B := [33, 93, 26]) fact0Input47 fact0Step18 (by decide +kernel)

theorem fact0Step20 : fact0D [91, 33, 26] :=
  checkedStep (x := 29) (A := [58, 91, 33, 26]) (B := [59, 26]) fact0Step19 fact0Step11 (by decide +kernel)

theorem fact0Step21 : fact0D [1, 2, 91, 26] :=
  checkedStep (x := 16) (A := [1, 2, 32]) (B := [91, 33, 26]) fact0Input2 fact0Step20 (by decide +kernel)

theorem fact0Step22 : fact0D [1, 91, 26] :=
  checkedStep (x := 1) (A := [1, 2, 91, 26]) (B := [3]) fact0Step21 fact0Input1 (by decide +kernel)

theorem fact0Step23 : fact0D [91, 26] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 91, 26]) fact0Input0 fact0Step22 (by decide +kernel)

theorem fact0Step24 : fact0D [21, 50, 53] :=
  checkedStep (x := 9) (A := [18, 21]) (B := [19, 50, 53]) fact0Input91 fact0Input107 (by decide +kernel)

theorem fact0Step25 : fact0D [23, 50, 53] :=
  checkedStep (x := 10) (A := [20, 23, 53]) (B := [21, 50, 53]) fact0Input92 fact0Step24 (by decide +kernel)

theorem fact0Step26 : fact0D [29, 58, 61] :=
  checkedStep (x := 13) (A := [26, 29]) (B := [27, 58, 61]) fact0Input95 fact0Input111 (by decide +kernel)

theorem fact0Step27 : fact0D [31, 58, 61] :=
  checkedStep (x := 14) (A := [28, 31, 61]) (B := [29, 58, 61]) fact0Input96 fact0Step26 (by decide +kernel)

theorem fact0Step28 : fact0D [1, 58, 61] :=
  checkedStep (x := 15) (A := [1, 30]) (B := [31, 58, 61]) fact0Input97 fact0Step27 (by decide +kernel)

theorem fact0Step29 : fact0D [58, 61] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 58, 61]) fact0Input0 fact0Step28 (by decide +kernel)

theorem fact0Step30 : fact0D [63, 93, 58] :=
  checkedStep (x := 30) (A := [60, 63, 93]) (B := [58, 61]) fact0Input112 fact0Step29 (by decide +kernel)

theorem fact0Step31 : fact0D [63, 90, 93] :=
  checkedStep (x := 29) (A := [63, 93, 58]) (B := [59, 90, 93]) fact0Step30 fact0Input127 (by decide +kernel)

theorem fact0Step32 : fact0D [31, 33, 90, 93] :=
  checkedStep (x := 31) (A := [31, 33, 62]) (B := [63, 90, 93]) fact0Input113 fact0Step31 (by decide +kernel)

theorem fact0Step33 : fact0D [1, 33, 90, 93] :=
  checkedStep (x := 15) (A := [1, 30]) (B := [31, 33, 90, 93]) fact0Input97 fact0Step32 (by decide +kernel)

theorem fact0Step34 : fact0D [33, 90, 93] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 33, 90, 93]) fact0Input0 fact0Step33 (by decide +kernel)

theorem fact0Step35 : fact0D [1, 2, 90, 93] :=
  checkedStep (x := 16) (A := [1, 2, 32]) (B := [33, 90, 93]) fact0Input2 fact0Step34 (by decide +kernel)

theorem fact0Step36 : fact0D [1, 90, 93] :=
  checkedStep (x := 1) (A := [1, 2, 90, 93]) (B := [3]) fact0Step35 fact0Input1 (by decide +kernel)

theorem fact0Step37 : fact0D [90, 93] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 90, 93]) fact0Input0 fact0Step36 (by decide +kernel)

theorem fact0Step38 : fact0D [95, 125, 90] :=
  checkedStep (x := 46) (A := [92, 95, 125]) (B := [90, 93]) fact0Input128 fact0Step37 (by decide +kernel)

theorem fact0Step39 : fact0D [123, 95, 90] :=
  checkedStep (x := 62) (A := [90, 123, 124]) (B := [95, 125, 90]) fact0Input63 fact0Step38 (by decide +kernel)

theorem fact0Step40 : fact0D [107, 141, 136] :=
  checkedStep (x := 69) (A := [107, 138, 141]) (B := [136, 139]) fact0Input151 fact0Input150 (by decide +kernel)

theorem fact0Step41 : fact0D [141, 104, 107] :=
  checkedStep (x := 68) (A := [107, 141, 136]) (B := [104, 107, 137]) fact0Step40 fact0Input134 (by decide +kernel)

theorem fact0Step42 : fact0D [137, 106, 140] :=
  checkedStep (x := 69) (A := [137, 138]) (B := [106, 139, 140]) fact0Input70 fact0Input71 (by decide +kernel)

theorem fact0Step43 : fact0D [105, 106, 140] :=
  checkedStep (x := 68) (A := [105, 106, 136]) (B := [137, 106, 140]) fact0Input54 fact0Step42 (by decide +kernel)

theorem fact0Step44 : fact0D [22, 55, 86] :=
  checkedStep (x := 44) (A := [55, 88, 22]) (B := [55, 86, 89]) fact0Step7 fact0Input125 (by decide +kernel)

theorem fact0Step45 : fact0D [55, 86, 20, 53] :=
  checkedStep (x := 11) (A := [22, 55, 86]) (B := [20, 23, 53]) fact0Step44 fact0Input92 (by decide +kernel)

theorem fact0Step46 : fact0D [55, 86, 53, 18] :=
  checkedStep (x := 10) (A := [55, 86, 20, 53]) (B := [18, 21]) fact0Step45 fact0Input91 (by decide +kernel)

theorem fact0Step47 : fact0D [84, 86, 53, 18] :=
  checkedStep (x := 27) (A := [53, 54, 84]) (B := [55, 86, 53, 18]) fact0Input28 fact0Step46 (by decide +kernel)

theorem fact0Step48 : fact0D [51, 84, 86, 18] :=
  checkedStep (x := 26) (A := [18, 51, 52]) (B := [84, 86, 53, 18]) fact0Input27 fact0Step47 (by decide +kernel)

theorem fact0Step49 : fact0D [1, 32] :=
  checkedStep (x := 1) (A := [1, 2, 32]) (B := [3]) fact0Input2 fact0Input1 (by decide +kernel)

theorem fact0Step50 : fact0D [32] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 32]) fact0Input0 fact0Step49 (by decide +kernel)

theorem fact0Step51 : fact0D [5] :=
  checkedStep (x := 1) (A := [2, 5]) (B := [3]) fact0Input83 fact0Input1 (by decide +kernel)

theorem fact0Step52 : fact0D [51, 18, 84, 117] :=
  checkedStep (x := 43) (A := [51, 84, 86, 18]) (B := [84, 87, 117]) fact0Step48 fact0Input124 (by decide +kernel)

theorem fact0Step53 : fact0D [18, 117, 51, 82] :=
  checkedStep (x := 42) (A := [51, 18, 84, 117]) (B := [51, 82, 85]) fact0Step52 fact0Input123 (by decide +kernel)

theorem fact0Step54 : fact0D [115, 18, 51, 82] :=
  checkedStep (x := 58) (A := [82, 115, 116]) (B := [18, 117, 51, 82]) fact0Input59 fact0Step53 (by decide +kernel)

theorem fact0Step55 : fact0D [22, 55, 86] :=
  checkedStep (x := 44) (A := [55, 88, 22]) (B := [55, 86, 89]) fact0Step7 fact0Input125 (by decide +kernel)

theorem fact0Step56 : fact0D [63, 93, 27, 58] :=
  checkedStep (x := 30) (A := [60, 63, 93]) (B := [27, 58, 61]) fact0Input112 fact0Input111 (by decide +kernel)

theorem fact0Step57 : fact0D [91, 63, 93, 58] :=
  checkedStep (x := 13) (A := [91, 26]) (B := [63, 93, 27, 58]) fact0Step23 fact0Step56 (by decide +kernel)

theorem fact0Step58 : fact0D [91, 63, 58] :=
  checkedStep (x := 46) (A := [58, 91, 92]) (B := [91, 63, 93, 58]) fact0Input47 fact0Step57 (by decide +kernel)

theorem fact0Step59 : fact0D [31, 33, 91, 58] :=
  checkedStep (x := 31) (A := [31, 33, 62]) (B := [91, 63, 58]) fact0Input113 fact0Step58 (by decide +kernel)

theorem fact0Step60 : fact0D [1, 33, 91, 58] :=
  checkedStep (x := 15) (A := [1, 30]) (B := [31, 33, 91, 58]) fact0Input97 fact0Step59 (by decide +kernel)

theorem fact0Step61 : fact0D [33, 91, 58] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 33, 91, 58]) fact0Input0 fact0Step60 (by decide +kernel)

theorem fact0Step62 : fact0D [1, 2, 91, 58] :=
  checkedStep (x := 16) (A := [1, 2, 32]) (B := [33, 91, 58]) fact0Input2 fact0Step61 (by decide +kernel)

theorem fact0Step63 : fact0D [1, 91, 58] :=
  checkedStep (x := 1) (A := [1, 2, 91, 58]) (B := [3]) fact0Step62 fact0Input1 (by decide +kernel)

theorem fact0Step64 : fact0D [91, 58] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 91, 58]) fact0Input0 fact0Step63 (by decide +kernel)

theorem fact0Step65 : fact0D [30] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 30]) fact0Input0 fact0Input97 (by decide +kernel)

theorem fact0Step66 : fact0D [28, 61] :=
  checkedStep (x := 15) (A := [30]) (B := [28, 31, 61]) fact0Step65 fact0Input96 (by decide +kernel)

theorem fact0Step67 : fact0D [1, 33, 62] :=
  checkedStep (x := 15) (A := [1, 30]) (B := [31, 33, 62]) fact0Input97 fact0Input113 (by decide +kernel)

theorem fact0Step68 : fact0D [33, 62] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 33, 62]) fact0Input0 fact0Step67 (by decide +kernel)

theorem fact0Step69 : fact0D [33, 60, 93] :=
  checkedStep (x := 31) (A := [33, 62]) (B := [60, 63, 93]) fact0Step68 fact0Input112 (by decide +kernel)

theorem fact0Step70 : fact0D [1, 2, 60, 93] :=
  checkedStep (x := 16) (A := [1, 2, 32]) (B := [33, 60, 93]) fact0Input2 fact0Step69 (by decide +kernel)

theorem fact0Step71 : fact0D [1, 60, 93] :=
  checkedStep (x := 1) (A := [1, 2, 60, 93]) (B := [3]) fact0Step70 fact0Input1 (by decide +kernel)

theorem fact0Step72 : fact0D [60, 93] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 60, 93]) fact0Input0 fact0Step71 (by decide +kernel)

theorem fact0Step73 : fact0D [1, 33, 62] :=
  checkedStep (x := 15) (A := [1, 30]) (B := [31, 33, 62]) fact0Input97 fact0Input113 (by decide +kernel)

theorem fact0Step74 : fact0D [33, 62] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 33, 62]) fact0Input0 fact0Step73 (by decide +kernel)

theorem fact0Step75 : fact0D [1, 2, 62] :=
  checkedStep (x := 16) (A := [1, 2, 32]) (B := [33, 62]) fact0Input2 fact0Step74 (by decide +kernel)

theorem fact0Step76 : fact0D [1, 62] :=
  checkedStep (x := 1) (A := [1, 2, 62]) (B := [3]) fact0Step75 fact0Input1 (by decide +kernel)

theorem fact0Step77 : fact0D [62] :=
  checkedStep (x := 0) (A := [0]) (B := [1, 62]) fact0Input0 fact0Step76 (by decide +kernel)

theorem fact0Step78 : fact0D [91, 28] :=
  checkedStep (x := 13) (A := [91, 26]) (B := [27, 28]) fact0Step23 fact0Input15 (by decide +kernel)

theorem fact0Step79 : fact0D [93, 28] :=
  checkedStep (x := 30) (A := [60, 93]) (B := [28, 61]) fact0Step72 fact0Step66 (by decide +kernel)

theorem fact0Step80 : fact0D [34, 64] :=
  checkedStep (x := 16) (A := [32]) (B := [33, 34, 64]) fact0Step50 fact0Input18 (by decide +kernel)

theorem fact0Step81 : fact0D [35, 36] :=
  checkedStep (x := 1) (A := [2, 35, 36]) (B := [3]) fact0Input19 fact0Input1 (by decide +kernel)

theorem fact0Step82 : fact0D [64, 36] :=
  checkedStep (x := 17) (A := [34, 64]) (B := [35, 36]) fact0Step80 fact0Step81 (by decide +kernel)

theorem fact0Step83 : fact0D [39, 40, 8] :=
  checkedStep (x := 3) (A := [6, 39, 40]) (B := [7, 8]) fact0Input21 fact0Input5 (by decide +kernel)

theorem fact0Step84 : fact0D [51, 52, 20] :=
  checkedStep (x := 9) (A := [18, 51, 52]) (B := [19, 20]) fact0Input27 fact0Input11 (by decide +kernel)

theorem fact0Step85 : fact0D [57, 88, 26] :=
  checkedStep (x := 29) (A := [57, 58, 88]) (B := [59, 26]) fact0Input30 fact0Step11 (by decide +kernel)

theorem fact0Step86 : fact0D [34, 66, 96] :=
  checkedStep (x := 32) (A := [34, 64]) (B := [65, 66, 96]) fact0Step80 fact0Input34 (by decide +kernel)

theorem fact0Step87 : fact0D [67, 68, 36] :=
  checkedStep (x := 17) (A := [34, 67, 68]) (B := [35, 36]) fact0Input35 fact0Step81 (by decide +kernel)

theorem fact0Step88 : fact0D [41, 42, 74, 104] :=
  checkedStep (x := 36) (A := [41, 42, 72]) (B := [73, 74, 104]) fact0Input22 fact0Input38 (by decide +kernel)

theorem fact0Step89 : fact0D [45, 46, 78, 108] :=
  checkedStep (x := 38) (A := [45, 46, 76]) (B := [77, 78, 108]) fact0Input24 fact0Input40 (by decide +kernel)

theorem fact0Step90 : fact0D [49, 50, 82, 112] :=
  checkedStep (x := 40) (A := [49, 50, 80]) (B := [81, 82, 112]) fact0Input26 fact0Input42 (by decide +kernel)

theorem fact0Step91 : fact0D [53, 54, 86, 116] :=
  checkedStep (x := 42) (A := [53, 54, 84]) (B := [85, 86, 116]) fact0Input28 fact0Input44 (by decide +kernel)

theorem fact0Step92 : fact0D [89, 120, 26] :=
  checkedStep (x := 45) (A := [89, 90, 120]) (B := [91, 26]) fact0Input46 fact0Step23 (by decide +kernel)

theorem fact0Step93 : fact0D [89, 120, 58] :=
  checkedStep (x := 45) (A := [89, 90, 120]) (B := [91, 58]) fact0Input46 fact0Step64 (by decide +kernel)

theorem fact0Step94 : fact0D [97, 98, 130] :=
  checkedStep (x := 64) (A := [97, 98, 128]) (B := [129, 130]) fact0Input50 fact0Input66 (by decide +kernel)

theorem fact0Step95 : fact0D [99, 100, 34, 68] :=
  checkedStep (x := 33) (A := [66, 99, 100]) (B := [34, 67, 68]) fact0Input51 fact0Input35 (by decide +kernel)

theorem fact0Step96 : fact0D [109, 110, 142] :=
  checkedStep (x := 70) (A := [109, 110, 140]) (B := [141, 142]) fact0Input56 fact0Input72 (by decide +kernel)

theorem fact0Step97 : fact0D [113, 114, 146] :=
  checkedStep (x := 72) (A := [113, 114, 144]) (B := [145, 146]) fact0Input58 fact0Input74 (by decide +kernel)

theorem fact0Step98 : fact0D [123, 124, 28] :=
  checkedStep (x := 45) (A := [90, 123, 124]) (B := [91, 28]) fact0Input63 fact0Step78 (by decide +kernel)

theorem fact0Step99 : fact0D [151, 152, 86, 120] :=
  checkedStep (x := 59) (A := [118, 151, 152]) (B := [86, 119, 120]) fact0Input77 fact0Input61 (by decide +kernel)

theorem fact0Step100 : fact0D [7, 37] :=
  checkedStep (x := 2) (A := [4, 7, 37]) (B := [5]) fact0Input84 fact0Step51 (by decide +kernel)

theorem fact0Step101 : fact0D [9, 37] :=
  checkedStep (x := 3) (A := [6, 9]) (B := [7, 37]) fact0Input85 fact0Step100 (by decide +kernel)

theorem fact0Step102 : fact0D [35, 7] :=
  checkedStep (x := 18) (A := [35, 36]) (B := [7, 37]) fact0Step81 fact0Step100 (by decide +kernel)

theorem fact0Step103 : fact0D [59, 24, 57] :=
  checkedStep (x := 13) (A := [59, 26]) (B := [24, 27, 57]) fact0Step11 fact0Input94 (by decide +kernel)

theorem fact0Step104 : fact0D [91, 24, 57] :=
  checkedStep (x := 13) (A := [91, 26]) (B := [24, 27, 57]) fact0Step23 fact0Input94 (by decide +kernel)

theorem fact0Step105 : fact0D [39, 69, 7] :=
  checkedStep (x := 18) (A := [36, 39, 69]) (B := [7, 37]) fact0Input100 fact0Step100 (by decide +kernel)

theorem fact0Step106 : fact0D [9, 38, 41] :=
  checkedStep (x := 3) (A := [6, 9]) (B := [7, 38, 41]) fact0Input85 fact0Input101 (by decide +kernel)

theorem fact0Step107 : fact0D [13, 42, 45] :=
  checkedStep (x := 5) (A := [10, 13]) (B := [11, 42, 45]) fact0Input87 fact0Input103 (by decide +kernel)

theorem fact0Step108 : fact0D [17, 46, 49] :=
  checkedStep (x := 7) (A := [14, 17]) (B := [15, 46, 49]) fact0Input89 fact0Input105 (by decide +kernel)

theorem fact0Step109 : fact0D [21, 50, 53] :=
  checkedStep (x := 9) (A := [18, 21]) (B := [19, 50, 53]) fact0Input91 fact0Input107 (by decide +kernel)

theorem fact0Step110 : fact0D [25, 54, 57] :=
  checkedStep (x := 11) (A := [22, 25]) (B := [23, 54, 57]) fact0Input93 fact0Input109 (by decide +kernel)

theorem fact0Step111 : fact0D [91, 56, 89] :=
  checkedStep (x := 29) (A := [91, 58]) (B := [56, 59, 89]) fact0Step64 fact0Input110 (by decide +kernel)

theorem fact0Step112 : fact0D [71, 101, 36, 39] :=
  checkedStep (x := 34) (A := [68, 71, 101]) (B := [36, 39, 69]) fact0Input116 fact0Input100 (by decide +kernel)

theorem fact0Step113 : fact0D [95, 125, 28] :=
  checkedStep (x := 46) (A := [92, 95, 125]) (B := [93, 28]) fact0Input128 fact0Step79 (by decide +kernel)

theorem fact0Step114 : fact0D [65, 94] :=
  checkedStep (x := 31) (A := [62]) (B := [63, 65, 94]) fact0Step77 fact0Input129 (by decide +kernel)

theorem fact0Step115 : fact0D [131, 96, 99] :=
  checkedStep (x := 64) (A := [128, 131]) (B := [96, 99, 129]) fact0Input146 fact0Input130 (by decide +kernel)

theorem fact0Step116 : fact0D [35, 69, 98, 101] :=
  checkedStep (x := 33) (A := [35, 66, 69]) (B := [67, 98, 101]) fact0Input115 fact0Input131 (by decide +kernel)

theorem fact0Step117 : fact0D [135, 100, 103] :=
  checkedStep (x := 66) (A := [132, 135]) (B := [100, 103, 133]) fact0Input148 fact0Input132 (by decide +kernel)

theorem fact0Step118 : fact0D [39, 73, 102, 105] :=
  checkedStep (x := 35) (A := [39, 70, 73]) (B := [71, 102, 105]) fact0Input117 fact0Input133 (by decide +kernel)

theorem fact0Step119 : fact0D [139, 104, 107] :=
  checkedStep (x := 68) (A := [136, 139]) (B := [104, 107, 137]) fact0Input150 fact0Input134 (by decide +kernel)

theorem fact0Step120 : fact0D [43, 77, 106, 109] :=
  checkedStep (x := 37) (A := [43, 74, 77]) (B := [75, 106, 109]) fact0Input119 fact0Input135 (by decide +kernel)

theorem fact0Step121 : fact0D [143, 108, 111] :=
  checkedStep (x := 70) (A := [140, 143]) (B := [108, 111, 141]) fact0Input152 fact0Input136 (by decide +kernel)

theorem fact0Step122 : fact0D [47, 81, 110, 113] :=
  checkedStep (x := 39) (A := [47, 78, 81]) (B := [79, 110, 113]) fact0Input121 fact0Input137 (by decide +kernel)

theorem fact0Step123 : fact0D [147, 112, 115] :=
  checkedStep (x := 72) (A := [144, 147]) (B := [112, 115, 145]) fact0Input154 fact0Input138 (by decide +kernel)

theorem fact0Step124 : fact0D [51, 85, 114, 117] :=
  checkedStep (x := 41) (A := [51, 82, 85]) (B := [83, 114, 117]) fact0Input123 fact0Input139 (by decide +kernel)

theorem fact0Step125 : fact0D [151, 116, 119] :=
  checkedStep (x := 74) (A := [148, 151]) (B := [116, 119, 149]) fact0Input156 fact0Input140 (by decide +kernel)

theorem fact0Step126 : fact0D [93, 122, 125] :=
  checkedStep (x := 45) (A := [90, 93]) (B := [91, 122, 125]) fact0Step37 fact0Input143 (by decide +kernel)

theorem fact0Step127 : fact0D [159, 124, 127] :=
  checkedStep (x := 78) (A := [156, 159]) (B := [124, 127, 157]) fact0Input160 fact0Input144 (by decide +kernel)

theorem fact0Step128 : fact0D [65, 97, 126] :=
  checkedStep (x := 47) (A := [65, 94]) (B := [95, 97, 126]) fact0Step114 fact0Input145 (by decide +kernel)

theorem fact0Step129 : fact0D [55, 88, 24] :=
  checkedStep (x := 11) (A := [55, 88, 22]) (B := [23, 24]) fact0Step7 fact0Input13 (by decide +kernel)

theorem fact0Step130 : fact0D [87, 88, 22] :=
  checkedStep (x := 27) (A := [54, 87, 88]) (B := [55, 88, 22]) fact0Input45 fact0Step7 (by decide +kernel)

theorem fact0Step131 : fact0D [55, 86, 20, 53] :=
  checkedStep (x := 11) (A := [22, 55, 86]) (B := [20, 23, 53]) fact0Step55 fact0Input92 (by decide +kernel)

theorem fact0Step132 : fact0D [22, 55, 84, 117] :=
  checkedStep (x := 43) (A := [22, 55, 86]) (B := [84, 87, 117]) fact0Step55 fact0Input124 (by decide +kernel)

theorem fact0Step133 : fact0D [71, 72, 40, 8] :=
  checkedStep (x := 19) (A := [38, 71, 72]) (B := [39, 40, 8]) fact0Input37 fact0Step83 (by decide +kernel)

theorem fact0Step134 : fact0D [83, 84, 52, 20] :=
  checkedStep (x := 25) (A := [50, 83, 84]) (B := [51, 52, 20]) fact0Input43 fact0Step84 (by decide +kernel)

theorem fact0Step135 : fact0D [25, 88, 26] :=
  checkedStep (x := 28) (A := [25, 26, 56]) (B := [57, 88, 26]) fact0Input14 fact0Step85 (by decide +kernel)

theorem fact0Step136 : fact0D [99, 100, 68, 36] :=
  checkedStep (x := 33) (A := [66, 99, 100]) (B := [67, 68, 36]) fact0Input51 fact0Step87 (by decide +kernel)

theorem fact0Step137 : fact0D [57, 120, 26] :=
  checkedStep (x := 44) (A := [57, 88, 26]) (B := [89, 120, 26]) fact0Step85 fact0Step92 (by decide +kernel)

theorem fact0Step138 : fact0D [120, 56, 89] :=
  checkedStep (x := 29) (A := [89, 120, 58]) (B := [56, 59, 89]) fact0Step93 fact0Input110 (by decide +kernel)

theorem fact0Step139 : fact0D [65, 66, 98, 130] :=
  checkedStep (x := 48) (A := [65, 66, 96]) (B := [97, 98, 130]) fact0Input34 fact0Step94 (by decide +kernel)

theorem fact0Step140 : fact0D [34, 66, 98, 130] :=
  checkedStep (x := 48) (A := [34, 66, 96]) (B := [97, 98, 130]) fact0Step86 fact0Step94 (by decide +kernel)

theorem fact0Step141 : fact0D [155, 156, 124, 28] :=
  checkedStep (x := 61) (A := [122, 155, 156]) (B := [123, 124, 28]) fact0Input79 fact0Step98 (by decide +kernel)

theorem fact0Step142 : fact0D [89, 59, 24] :=
  checkedStep (x := 28) (A := [56, 59, 89]) (B := [59, 24, 57]) fact0Input110 fact0Step103 (by decide +kernel)

theorem fact0Step143 : fact0D [71, 101, 39, 7] :=
  checkedStep (x := 34) (A := [68, 71, 101]) (B := [39, 69, 7]) fact0Input116 fact0Step105 (by decide +kernel)

theorem fact0Step144 : fact0D [9, 41, 70, 73] :=
  checkedStep (x := 19) (A := [9, 38, 41]) (B := [39, 70, 73]) fact0Step106 fact0Input117 (by decide +kernel)

theorem fact0Step145 : fact0D [13, 45, 74, 77] :=
  checkedStep (x := 21) (A := [13, 42, 45]) (B := [43, 74, 77]) fact0Step107 fact0Input119 (by decide +kernel)

theorem fact0Step146 : fact0D [17, 49, 78, 81] :=
  checkedStep (x := 23) (A := [17, 46, 49]) (B := [47, 78, 81]) fact0Step108 fact0Input121 (by decide +kernel)

theorem fact0Step147 : fact0D [21, 53, 82, 85] :=
  checkedStep (x := 25) (A := [21, 50, 53]) (B := [51, 82, 85]) fact0Step109 fact0Input123 (by decide +kernel)

theorem fact0Step148 : fact0D [89, 91, 24] :=
  checkedStep (x := 28) (A := [91, 56, 89]) (B := [91, 24, 57]) fact0Step111 fact0Step104 (by decide +kernel)

theorem fact0Step149 : fact0D [121, 91, 56] :=
  checkedStep (x := 44) (A := [88, 91, 121]) (B := [91, 56, 89]) fact0Input126 fact0Step111 (by decide +kernel)

theorem fact0Step150 : fact0D [131, 99, 64, 67] :=
  checkedStep (x := 48) (A := [131, 96, 99]) (B := [64, 67, 97]) fact0Step115 fact0Input114 (by decide +kernel)

theorem fact0Step151 : fact0D [135, 103, 68, 71] :=
  checkedStep (x := 50) (A := [135, 100, 103]) (B := [68, 71, 101]) fact0Step117 fact0Input116 (by decide +kernel)

theorem fact0Step152 : fact0D [139, 107, 72, 75] :=
  checkedStep (x := 52) (A := [139, 104, 107]) (B := [72, 75, 105]) fact0Step119 fact0Input118 (by decide +kernel)

theorem fact0Step153 : fact0D [143, 111, 76, 79] :=
  checkedStep (x := 54) (A := [143, 108, 111]) (B := [76, 79, 109]) fact0Step121 fact0Input120 (by decide +kernel)

theorem fact0Step154 : fact0D [147, 115, 80, 83] :=
  checkedStep (x := 56) (A := [147, 112, 115]) (B := [80, 83, 113]) fact0Step123 fact0Input122 (by decide +kernel)

theorem fact0Step155 : fact0D [87, 88, 24] :=
  checkedStep (x := 27) (A := [54, 87, 88]) (B := [55, 88, 24]) fact0Input45 fact0Step129 (by decide +kernel)

theorem fact0Step156 : fact0D [25, 120, 26] :=
  checkedStep (x := 44) (A := [25, 88, 26]) (B := [89, 120, 26]) fact0Step135 fact0Step92 (by decide +kernel)

theorem fact0Step157 : fact0D [120, 24, 57] :=
  checkedStep (x := 13) (A := [57, 120, 26]) (B := [24, 27, 57]) fact0Step137 fact0Input94 (by decide +kernel)

theorem fact0Step158 : fact0D [120, 89, 24] :=
  checkedStep (x := 29) (A := [89, 120, 58]) (B := [89, 59, 24]) fact0Step93 fact0Step142 (by decide +kernel)

theorem fact0Step159 : fact0D [121, 91, 24] :=
  checkedStep (x := 44) (A := [88, 91, 121]) (B := [89, 91, 24]) fact0Input126 fact0Step148 (by decide +kernel)

theorem fact0Step160 : fact0D [120, 54, 57] :=
  checkedStep (x := 12) (A := [120, 24, 57]) (B := [25, 54, 57]) fact0Step157 fact0Step110 (by decide +kernel)

theorem fact0Step161 : fact0D [120, 89, 22] :=
  checkedStep (x := 12) (A := [120, 89, 24]) (B := [22, 25]) fact0Step158 fact0Input93 (by decide +kernel)

theorem fact0Step162 : fact0D [87, 120, 24] :=
  checkedStep (x := 44) (A := [87, 88, 24]) (B := [120, 89, 24]) fact0Step155 fact0Step158 (by decide +kernel)

theorem fact0Step163 : fact0D [123, 153, 91, 24] :=
  checkedStep (x := 60) (A := [120, 123, 153]) (B := [121, 91, 24]) fact0Input142 fact0Step159 (by decide +kernel)

theorem fact0Step164 : fact0D [89, 120, 54] :=
  checkedStep (x := 28) (A := [120, 56, 89]) (B := [120, 54, 57]) fact0Step138 fact0Step160 (by decide +kernel)

theorem fact0Step165 : fact0D [87, 120, 22] :=
  checkedStep (x := 44) (A := [87, 88, 22]) (B := [120, 89, 22]) fact0Step130 fact0Step161 (by decide +kernel)

theorem fact0Step166 : fact0D [24, 87, 118] :=
  checkedStep (x := 60) (A := [87, 120, 24]) (B := [87, 118, 121]) fact0Step162 fact0Input141 (by decide +kernel)

theorem fact0Step167 : fact0D [119, 120, 24] :=
  checkedStep (x := 43) (A := [86, 119, 120]) (B := [87, 120, 24]) fact0Input61 fact0Step162 (by decide +kernel)

theorem fact0Step168 : fact0D [87, 120, 54] :=
  checkedStep (x := 44) (A := [54, 87, 88]) (B := [89, 120, 54]) fact0Input45 fact0Step164 (by decide +kernel)

theorem fact0Step169 : fact0D [22, 87, 118] :=
  checkedStep (x := 60) (A := [87, 120, 22]) (B := [87, 118, 121]) fact0Step165 fact0Input141 (by decide +kernel)

theorem fact0Step170 : fact0D [151, 152, 120, 24] :=
  checkedStep (x := 59) (A := [118, 151, 152]) (B := [119, 120, 24]) fact0Input77 fact0Step167 (by decide +kernel)

theorem fact0Step171 : fact0D [54, 87, 118] :=
  checkedStep (x := 60) (A := [87, 120, 54]) (B := [87, 118, 121]) fact0Step168 fact0Input141 (by decide +kernel)

theorem fact0Step172 : fact0D [119, 120, 54] :=
  checkedStep (x := 43) (A := [86, 119, 120]) (B := [87, 120, 54]) fact0Input61 fact0Step168 (by decide +kernel)

theorem fact0Step173 : fact0D [22, 87, 116, 149] :=
  checkedStep (x := 59) (A := [22, 87, 118]) (B := [116, 119, 149]) fact0Step169 fact0Input140 (by decide +kernel)

theorem fact0Step174 : fact0D [55, 22, 118] :=
  checkedStep (x := 43) (A := [22, 55, 86]) (B := [22, 87, 118]) fact0Step55 fact0Step169 (by decide +kernel)

theorem fact0Step175 : fact0D [87, 118, 52, 85] :=
  checkedStep (x := 27) (A := [54, 87, 118]) (B := [52, 55, 85]) fact0Step171 fact0Input108 (by decide +kernel)

theorem fact0Step176 : fact0D [151, 152, 120, 54] :=
  checkedStep (x := 59) (A := [118, 151, 152]) (B := [119, 120, 54]) fact0Input77 fact0Step172 (by decide +kernel)

theorem fact0Step177 : fact0D [55, 118, 20, 53] :=
  checkedStep (x := 11) (A := [55, 22, 118]) (B := [20, 23, 53]) fact0Step174 fact0Input92 (by decide +kernel)

theorem fact0Step178 : fact0D [55, 22, 151, 116] :=
  checkedStep (x := 59) (A := [55, 22, 118]) (B := [151, 116, 119]) fact0Step174 fact0Step125 (by decide +kernel)

theorem fact0Step179 : fact0D [51, 18, 84, 117] :=
  checkedStep (x := 43) (A := [51, 84, 86, 18]) (B := [84, 87, 117]) fact0Step48 fact0Input124 (by decide +kernel)

theorem fact0Step180 : fact0D [53, 116, 22, 86] :=
  checkedStep (x := 27) (A := [53, 54, 86, 116]) (B := [22, 55, 86]) fact0Step91 fact0Step55 (by decide +kernel)

theorem fact0Step181 : fact0D [53, 116, 54, 118] :=
  checkedStep (x := 43) (A := [53, 54, 86, 116]) (B := [54, 87, 118]) fact0Step91 fact0Step171 (by decide +kernel)

theorem fact0Step182 : fact0D [116, 86, 20, 53] :=
  checkedStep (x := 27) (A := [53, 54, 86, 116]) (B := [55, 86, 20, 53]) fact0Step91 fact0Step131 (by decide +kernel)

theorem fact0Step183 : fact0D [36, 66, 98, 130] :=
  checkedStep (x := 32) (A := [64, 36]) (B := [65, 66, 98, 130]) fact0Step82 fact0Step139 (by decide +kernel)

theorem fact0Step184 : fact0D [98, 130, 66, 69] :=
  checkedStep (x := 17) (A := [34, 66, 98, 130]) (B := [35, 66, 69]) fact0Step140 fact0Input115 (by decide +kernel)

theorem fact0Step185 : fact0D [98, 130, 34, 68] :=
  checkedStep (x := 33) (A := [34, 66, 98, 130]) (B := [34, 67, 68]) fact0Step140 fact0Input35 (by decide +kernel)

theorem fact0Step186 : fact0D [116, 118, 52, 85] :=
  checkedStep (x := 43) (A := [85, 86, 116]) (B := [87, 118, 52, 85]) fact0Input44 fact0Step175 (by decide +kernel)

theorem fact0Step187 : fact0D [151, 22, 55, 84] :=
  checkedStep (x := 58) (A := [55, 22, 151, 116]) (B := [22, 55, 84, 117]) fact0Step178 fact0Step132 (by decide +kernel)

theorem fact0Step188 : fact0D [18, 51, 114, 117] :=
  checkedStep (x := 42) (A := [51, 18, 84, 117]) (B := [51, 85, 114, 117]) fact0Step179 fact0Step124 (by decide +kernel)

theorem fact0Step189 : fact0D [53, 22, 116, 149] :=
  checkedStep (x := 43) (A := [53, 116, 22, 86]) (B := [22, 87, 116, 149]) fact0Step180 fact0Step173 (by decide +kernel)

theorem fact0Step190 : fact0D [116, 118, 20, 53] :=
  checkedStep (x := 27) (A := [53, 116, 54, 118]) (B := [55, 118, 20, 53]) fact0Step181 fact0Step177 (by decide +kernel)

theorem fact0Step191 : fact0D [98, 130, 68, 36] :=
  checkedStep (x := 33) (A := [36, 66, 98, 130]) (B := [67, 68, 36]) fact0Step183 fact0Step87 (by decide +kernel)

theorem fact0Step192 : fact0D [130, 69, 98, 101] :=
  checkedStep (x := 33) (A := [98, 130, 66, 69]) (B := [67, 98, 101]) fact0Step184 fact0Input131 (by decide +kernel)

theorem fact0Step193 : fact0D [34, 68, 98, 132] :=
  checkedStep (x := 65) (A := [98, 130, 34, 68]) (B := [98, 131, 132]) fact0Step185 fact0Input67 (by decide +kernel)

theorem fact0Step194 : fact0D [52, 85, 116, 149] :=
  checkedStep (x := 59) (A := [116, 118, 52, 85]) (B := [116, 119, 149]) fact0Step186 fact0Input140 (by decide +kernel)

theorem fact0Step195 : fact0D [116, 149, 20, 53] :=
  checkedStep (x := 11) (A := [53, 22, 116, 149]) (B := [20, 23, 53]) fact0Step189 fact0Input92 (by decide +kernel)

theorem fact0Step196 : fact0D [116, 149, 50, 53] :=
  checkedStep (x := 11) (A := [53, 22, 116, 149]) (B := [23, 50, 53]) fact0Step189 fact0Step25 (by decide +kernel)

theorem fact0Step197 : fact0D [20, 53, 118, 148] :=
  checkedStep (x := 58) (A := [116, 118, 20, 53]) (B := [117, 118, 148]) fact0Step190 fact0Input60 (by decide +kernel)

theorem fact0Step198 : fact0D [68, 36, 130, 133] :=
  checkedStep (x := 49) (A := [98, 130, 68, 36]) (B := [99, 130, 133]) fact0Step191 fact0Input147 (by decide +kernel)

theorem fact0Step199 : fact0D [68, 36, 98, 132] :=
  checkedStep (x := 65) (A := [98, 130, 68, 36]) (B := [98, 131, 132]) fact0Step191 fact0Input67 (by decide +kernel)

theorem fact0Step200 : fact0D [69, 101, 130, 133] :=
  checkedStep (x := 49) (A := [130, 69, 98, 101]) (B := [99, 130, 133]) fact0Step192 fact0Input147 (by decide +kernel)

theorem fact0Step201 : fact0D [132, 100, 34, 68] :=
  checkedStep (x := 49) (A := [34, 68, 98, 132]) (B := [99, 100, 34, 68]) fact0Step193 fact0Step95 (by decide +kernel)

theorem fact0Step202 : fact0D [116, 149, 53, 18] :=
  checkedStep (x := 10) (A := [116, 149, 20, 53]) (B := [18, 21]) fact0Step195 fact0Input91 (by decide +kernel)

theorem fact0Step203 : fact0D [85, 116, 149, 50] :=
  checkedStep (x := 26) (A := [52, 85, 116, 149]) (B := [116, 149, 50, 53]) fact0Step194 fact0Step196 (by decide +kernel)

theorem fact0Step204 : fact0D [132, 100, 68, 36] :=
  checkedStep (x := 49) (A := [68, 36, 98, 132]) (B := [99, 100, 68, 36]) fact0Step199 fact0Step136 (by decide +kernel)

theorem fact0Step205 : fact0D [132, 100, 68, 7] :=
  checkedStep (x := 17) (A := [132, 100, 34, 68]) (B := [35, 7]) fact0Step201 fact0Step102 (by decide +kernel)

theorem fact0Step206 : fact0D [51, 116, 149, 18] :=
  checkedStep (x := 26) (A := [18, 51, 52]) (B := [116, 149, 53, 18]) fact0Input27 fact0Step202 (by decide +kernel)

theorem fact0Step207 : fact0D [83, 116, 149, 50] :=
  checkedStep (x := 42) (A := [50, 83, 84]) (B := [85, 116, 149, 50]) fact0Input43 fact0Step203 (by decide +kernel)

theorem fact0Step208 : fact0D [132, 100, 38, 68] :=
  checkedStep (x := 18) (A := [132, 100, 68, 36]) (B := [37, 38, 68]) fact0Step204 fact0Input20 (by decide +kernel)

theorem fact0Step209 : fact0D [132, 100, 36, 39] :=
  checkedStep (x := 34) (A := [132, 100, 68, 36]) (B := [36, 39, 69]) fact0Step204 fact0Input100 (by decide +kernel)

theorem fact0Step210 : fact0D [132, 100, 39, 7] :=
  checkedStep (x := 34) (A := [132, 100, 68, 7]) (B := [39, 69, 7]) fact0Step205 fact0Step105 (by decide +kernel)

theorem fact0Step211 : fact0D [149, 18, 51, 114] :=
  checkedStep (x := 58) (A := [51, 116, 149, 18]) (B := [18, 51, 114, 117]) fact0Step206 fact0Step188 (by decide +kernel)

theorem fact0Step212 : fact0D [149, 50, 83, 114] :=
  checkedStep (x := 58) (A := [83, 116, 149, 50]) (B := [83, 114, 117]) fact0Step207 fact0Input139 (by decide +kernel)

theorem fact0Step213 : fact0D [132, 38, 70, 100] :=
  checkedStep (x := 34) (A := [132, 100, 38, 68]) (B := [69, 70, 100]) fact0Step208 fact0Input36 (by decide +kernel)

theorem fact0Step214 : fact0D [36, 39, 102, 132] :=
  checkedStep (x := 50) (A := [132, 100, 36, 39]) (B := [101, 102, 132]) fact0Step209 fact0Input52 (by decide +kernel)

theorem fact0Step215 : fact0D [36, 39, 100, 103] :=
  checkedStep (x := 66) (A := [132, 100, 36, 39]) (B := [100, 103, 133]) fact0Step209 fact0Input132 (by decide +kernel)

theorem fact0Step216 : fact0D [39, 7, 102, 132] :=
  checkedStep (x := 50) (A := [132, 100, 39, 7]) (B := [101, 102, 132]) fact0Step210 fact0Input52 (by decide +kernel)

theorem fact0Step217 : fact0D [39, 7, 100, 103] :=
  checkedStep (x := 66) (A := [132, 100, 39, 7]) (B := [100, 103, 133]) fact0Step210 fact0Input132 (by decide +kernel)

theorem fact0Step218 : fact0D [18, 51, 146, 149] :=
  checkedStep (x := 57) (A := [149, 18, 51, 114]) (B := [115, 146, 149]) fact0Step211 fact0Input155 (by decide +kernel)

theorem fact0Step219 : fact0D [147, 18, 51, 114] :=
  checkedStep (x := 74) (A := [114, 147, 148]) (B := [149, 18, 51, 114]) fact0Input75 fact0Step211 (by decide +kernel)

theorem fact0Step220 : fact0D [147, 50, 83, 114] :=
  checkedStep (x := 74) (A := [114, 147, 148]) (B := [149, 50, 83, 114]) fact0Input75 fact0Step212 (by decide +kernel)

theorem fact0Step221 : fact0D [38, 70, 102, 132] :=
  checkedStep (x := 50) (A := [132, 38, 70, 100]) (B := [101, 102, 132]) fact0Step213 fact0Input52 (by decide +kernel)

theorem fact0Step222 : fact0D [36, 39, 102, 134] :=
  checkedStep (x := 66) (A := [36, 39, 102, 132]) (B := [133, 134]) fact0Step214 fact0Input68 (by decide +kernel)

theorem fact0Step223 : fact0D [103, 71, 36, 39] :=
  checkedStep (x := 50) (A := [36, 39, 100, 103]) (B := [71, 101, 36, 39]) fact0Step215 fact0Step112 (by decide +kernel)

theorem fact0Step224 : fact0D [39, 7, 102, 134] :=
  checkedStep (x := 66) (A := [39, 7, 102, 132]) (B := [133, 134]) fact0Step216 fact0Input68 (by decide +kernel)

theorem fact0Step225 : fact0D [103, 71, 39, 7] :=
  checkedStep (x := 50) (A := [39, 7, 100, 103]) (B := [71, 101, 39, 7]) fact0Step217 fact0Step143 (by decide +kernel)

theorem fact0Step226 : fact0D [18, 51, 147, 112] :=
  checkedStep (x := 57) (A := [147, 18, 51, 114]) (B := [147, 112, 115]) fact0Step219 fact0Step123 (by decide +kernel)

theorem fact0Step227 : fact0D [113, 18, 51, 114] :=
  checkedStep (x := 73) (A := [113, 114, 146]) (B := [147, 18, 51, 114]) fact0Step97 fact0Step219 (by decide +kernel)

theorem fact0Step228 : fact0D [50, 83, 147, 112] :=
  checkedStep (x := 57) (A := [147, 50, 83, 114]) (B := [147, 112, 115]) fact0Step220 fact0Step123 (by decide +kernel)

theorem fact0Step229 : fact0D [50, 147, 80, 83] :=
  checkedStep (x := 57) (A := [147, 50, 83, 114]) (B := [147, 115, 80, 83]) fact0Step220 fact0Step154 (by decide +kernel)

theorem fact0Step230 : fact0D [38, 70, 102, 134] :=
  checkedStep (x := 66) (A := [38, 70, 102, 132]) (B := [133, 134]) fact0Step221 fact0Input68 (by decide +kernel)

theorem fact0Step231 : fact0D [39, 102, 134, 9] :=
  checkedStep (x := 18) (A := [36, 39, 102, 134]) (B := [9, 37]) fact0Step222 fact0Step101 (by decide +kernel)

theorem fact0Step232 : fact0D [103, 71, 39, 9] :=
  checkedStep (x := 18) (A := [103, 71, 36, 39]) (B := [9, 37]) fact0Step223 fact0Step101 (by decide +kernel)

theorem fact0Step233 : fact0D [40, 39, 102, 134] :=
  checkedStep (x := 3) (A := [6, 39, 40]) (B := [39, 7, 102, 134]) fact0Input21 fact0Step224 (by decide +kernel)

theorem fact0Step234 : fact0D [40, 103, 71, 39] :=
  checkedStep (x := 3) (A := [6, 39, 40]) (B := [103, 71, 39, 7]) fact0Input21 fact0Step225 (by decide +kernel)

theorem fact0Step235 : fact0D [113, 18, 51, 82] :=
  checkedStep (x := 57) (A := [113, 18, 51, 114]) (B := [115, 18, 51, 82]) fact0Step227 fact0Step54 (by decide +kernel)

theorem fact0Step236 : fact0D [81, 50, 147, 112] :=
  checkedStep (x := 41) (A := [81, 82, 112]) (B := [50, 83, 147, 112]) fact0Input42 fact0Step228 (by decide +kernel)

theorem fact0Step237 : fact0D [49, 50, 147, 112] :=
  checkedStep (x := 41) (A := [49, 50, 82, 112]) (B := [50, 83, 147, 112]) fact0Step90 fact0Step228 (by decide +kernel)

theorem fact0Step238 : fact0D [145, 50, 80, 83] :=
  checkedStep (x := 73) (A := [145, 146]) (B := [50, 147, 80, 83]) fact0Input74 fact0Step229 (by decide +kernel)

theorem fact0Step239 : fact0D [102, 134, 70, 73] :=
  checkedStep (x := 19) (A := [38, 70, 102, 134]) (B := [39, 70, 73]) fact0Step230 fact0Input117 (by decide +kernel)

theorem fact0Step240 : fact0D [102, 134, 38, 72] :=
  checkedStep (x := 35) (A := [38, 70, 102, 134]) (B := [38, 71, 72]) fact0Step230 fact0Input37 (by decide +kernel)

theorem fact0Step241 : fact0D [38, 134, 102, 105] :=
  checkedStep (x := 35) (A := [38, 70, 102, 134]) (B := [71, 102, 105]) fact0Step230 fact0Input133 (by decide +kernel)

theorem fact0Step242 : fact0D [39, 9, 134, 137] :=
  checkedStep (x := 51) (A := [39, 102, 134, 9]) (B := [103, 134, 137]) fact0Step231 fact0Input149 (by decide +kernel)

theorem fact0Step243 : fact0D [39, 9, 102, 136] :=
  checkedStep (x := 67) (A := [39, 102, 134, 9]) (B := [102, 135, 136]) fact0Step231 fact0Input69 (by decide +kernel)

theorem fact0Step244 : fact0D [41, 103, 71, 9] :=
  checkedStep (x := 19) (A := [9, 38, 41]) (B := [103, 71, 39, 9]) fact0Step106 fact0Step232 (by decide +kernel)

theorem fact0Step245 : fact0D [72, 40, 103, 71] :=
  checkedStep (x := 19) (A := [38, 71, 72]) (B := [40, 103, 71, 39]) fact0Input37 fact0Step234 (by decide +kernel)

theorem fact0Step246 : fact0D [18, 51, 80, 113] :=
  checkedStep (x := 41) (A := [113, 18, 51, 82]) (B := [80, 83, 113]) fact0Step235 fact0Input122 (by decide +kernel)

theorem fact0Step247 : fact0D [147, 112, 48, 81] :=
  checkedStep (x := 25) (A := [81, 50, 147, 112]) (B := [48, 51, 81]) fact0Step236 fact0Input106 (by decide +kernel)

theorem fact0Step248 : fact0D [49, 18, 147, 112] :=
  checkedStep (x := 25) (A := [49, 50, 147, 112]) (B := [18, 51, 147, 112]) fact0Step237 fact0Step226 (by decide +kernel)

theorem fact0Step249 : fact0D [134, 73, 102, 105] :=
  checkedStep (x := 35) (A := [102, 134, 70, 73]) (B := [71, 102, 105]) fact0Step239 fact0Input133 (by decide +kernel)

theorem fact0Step250 : fact0D [72, 40, 102, 134] :=
  checkedStep (x := 19) (A := [102, 134, 38, 72]) (B := [40, 39, 102, 134]) fact0Step240 fact0Step233 (by decide +kernel)

theorem fact0Step251 : fact0D [105, 40, 102, 134] :=
  checkedStep (x := 19) (A := [38, 134, 102, 105]) (B := [40, 39, 102, 134]) fact0Step241 fact0Step233 (by decide +kernel)

theorem fact0Step252 : fact0D [41, 9, 134, 137] :=
  checkedStep (x := 19) (A := [9, 38, 41]) (B := [39, 9, 134, 137]) fact0Step106 fact0Step242 (by decide +kernel)

theorem fact0Step253 : fact0D [41, 9, 102, 136] :=
  checkedStep (x := 19) (A := [9, 38, 41]) (B := [39, 9, 102, 136]) fact0Step106 fact0Step243 (by decide +kernel)

theorem fact0Step254 : fact0D [104, 41, 103, 9] :=
  checkedStep (x := 35) (A := [70, 103, 104]) (B := [41, 103, 71, 9]) fact0Input53 fact0Step244 (by decide +kernel)

theorem fact0Step255 : fact0D [105, 41, 71, 9] :=
  checkedStep (x := 51) (A := [71, 102, 105]) (B := [41, 103, 71, 9]) fact0Input133 fact0Step244 (by decide +kernel)

theorem fact0Step256 : fact0D [104, 72, 40, 103] :=
  checkedStep (x := 35) (A := [70, 103, 104]) (B := [72, 40, 103, 71]) fact0Input53 fact0Step245 (by decide +kernel)

theorem fact0Step257 : fact0D [49, 18, 80, 113] :=
  checkedStep (x := 25) (A := [49, 50, 80]) (B := [18, 51, 80, 113]) fact0Input26 fact0Step246 (by decide +kernel)

theorem fact0Step258 : fact0D [145, 112, 48, 81] :=
  checkedStep (x := 73) (A := [145, 146]) (B := [147, 112, 48, 81]) fact0Input74 fact0Step247 (by decide +kernel)

theorem fact0Step259 : fact0D [147, 112, 16, 49] :=
  checkedStep (x := 9) (A := [49, 18, 147, 112]) (B := [16, 19, 49]) fact0Step248 fact0Input90 (by decide +kernel)

theorem fact0Step260 : fact0D [73, 105, 134, 137] :=
  checkedStep (x := 51) (A := [134, 73, 102, 105]) (B := [103, 134, 137]) fact0Step249 fact0Input149 (by decide +kernel)

theorem fact0Step261 : fact0D [72, 40, 134, 137] :=
  checkedStep (x := 51) (A := [72, 40, 102, 134]) (B := [103, 134, 137]) fact0Step250 fact0Input149 (by decide +kernel)

theorem fact0Step262 : fact0D [72, 40, 102, 136] :=
  checkedStep (x := 67) (A := [72, 40, 102, 134]) (B := [102, 135, 136]) fact0Step250 fact0Input69 (by decide +kernel)

theorem fact0Step263 : fact0D [105, 40, 134, 137] :=
  checkedStep (x := 51) (A := [105, 40, 102, 134]) (B := [103, 134, 137]) fact0Step251 fact0Input149 (by decide +kernel)

theorem fact0Step264 : fact0D [136, 104, 41, 9] :=
  checkedStep (x := 51) (A := [41, 9, 102, 136]) (B := [104, 41, 103, 9]) fact0Step253 fact0Step254 (by decide +kernel)

theorem fact0Step265 : fact0D [73, 105, 41, 9] :=
  checkedStep (x := 35) (A := [9, 41, 70, 73]) (B := [105, 41, 71, 9]) fact0Step144 fact0Step255 (by decide +kernel)

theorem fact0Step266 : fact0D [80, 113, 16, 49] :=
  checkedStep (x := 9) (A := [49, 18, 80, 113]) (B := [16, 19, 49]) fact0Step257 fact0Input90 (by decide +kernel)

theorem fact0Step267 : fact0D [145, 112, 16, 49] :=
  checkedStep (x := 73) (A := [145, 146]) (B := [147, 112, 16, 49]) fact0Input74 fact0Step259 (by decide +kernel)

theorem fact0Step268 : fact0D [136, 104, 72, 40] :=
  checkedStep (x := 51) (A := [72, 40, 102, 136]) (B := [104, 72, 40, 103]) fact0Step262 fact0Step256 (by decide +kernel)

theorem fact0Step269 : fact0D [11, 136, 104, 41] :=
  checkedStep (x := 4) (A := [8, 11, 41]) (B := [136, 104, 41, 9]) fact0Input86 fact0Step264 (by decide +kernel)

theorem fact0Step270 : fact0D [11, 73, 105, 41] :=
  checkedStep (x := 4) (A := [8, 11, 41]) (B := [73, 105, 41, 9]) fact0Input86 fact0Step265 (by decide +kernel)

theorem fact0Step271 : fact0D [80, 113, 49, 14] :=
  checkedStep (x := 8) (A := [80, 113, 16, 49]) (B := [14, 17]) fact0Step266 fact0Input89 (by decide +kernel)

theorem fact0Step272 : fact0D [145, 112, 49, 14] :=
  checkedStep (x := 8) (A := [145, 112, 16, 49]) (B := [14, 17]) fact0Step267 fact0Input89 (by decide +kernel)

theorem fact0Step273 : fact0D [145, 112, 46, 49] :=
  checkedStep (x := 8) (A := [145, 112, 16, 49]) (B := [17, 46, 49]) fact0Step267 fact0Step108 (by decide +kernel)

theorem fact0Step274 : fact0D [136, 104, 42, 72] :=
  checkedStep (x := 20) (A := [136, 104, 72, 40]) (B := [41, 42, 72]) fact0Step268 fact0Input22 (by decide +kernel)

theorem fact0Step275 : fact0D [136, 104, 40, 43] :=
  checkedStep (x := 36) (A := [136, 104, 72, 40]) (B := [40, 43, 73]) fact0Step268 fact0Input102 (by decide +kernel)

theorem fact0Step276 : fact0D [43, 11, 73, 105] :=
  checkedStep (x := 20) (A := [40, 43, 73]) (B := [11, 73, 105, 41]) fact0Input102 fact0Step270 (by decide +kernel)

theorem fact0Step277 : fact0D [47, 80, 113, 14] :=
  checkedStep (x := 24) (A := [14, 47, 48]) (B := [80, 113, 49, 14]) fact0Input25 fact0Step271 (by decide +kernel)

theorem fact0Step278 : fact0D [47, 145, 112, 14] :=
  checkedStep (x := 24) (A := [14, 47, 48]) (B := [145, 112, 49, 14]) fact0Input25 fact0Step272 (by decide +kernel)

theorem fact0Step279 : fact0D [81, 145, 112, 46] :=
  checkedStep (x := 24) (A := [145, 112, 48, 81]) (B := [145, 112, 46, 49]) fact0Step258 fact0Step273 (by decide +kernel)

theorem fact0Step280 : fact0D [136, 42, 74, 104] :=
  checkedStep (x := 36) (A := [136, 104, 42, 72]) (B := [73, 74, 104]) fact0Step274 fact0Input38 (by decide +kernel)

theorem fact0Step281 : fact0D [43, 11, 136, 104] :=
  checkedStep (x := 20) (A := [136, 104, 40, 43]) (B := [11, 136, 104, 41]) fact0Step275 fact0Step269 (by decide +kernel)

theorem fact0Step282 : fact0D [75, 43, 11, 105] :=
  checkedStep (x := 36) (A := [72, 75, 105]) (B := [43, 11, 73, 105]) fact0Input118 fact0Step276 (by decide +kernel)

theorem fact0Step283 : fact0D [113, 14, 47, 78] :=
  checkedStep (x := 40) (A := [47, 80, 113, 14]) (B := [47, 78, 81]) fact0Step277 fact0Input121 (by decide +kernel)

theorem fact0Step284 : fact0D [14, 47, 110, 113] :=
  checkedStep (x := 40) (A := [47, 80, 113, 14]) (B := [47, 81, 110, 113]) fact0Step277 fact0Step122 (by decide +kernel)

theorem fact0Step285 : fact0D [79, 145, 112, 46] :=
  checkedStep (x := 40) (A := [46, 79, 80]) (B := [81, 145, 112, 46]) fact0Input41 fact0Step279 (by decide +kernel)

theorem fact0Step286 : fact0D [42, 74, 106, 136] :=
  checkedStep (x := 52) (A := [136, 42, 74, 104]) (B := [105, 106, 136]) fact0Step280 fact0Input54 (by decide +kernel)

theorem fact0Step287 : fact0D [43, 11, 106, 136] :=
  checkedStep (x := 52) (A := [43, 11, 136, 104]) (B := [105, 106, 136]) fact0Step281 fact0Input54 (by decide +kernel)

theorem fact0Step288 : fact0D [43, 11, 104, 107] :=
  checkedStep (x := 68) (A := [43, 11, 136, 104]) (B := [104, 107, 137]) fact0Step281 fact0Input134 (by decide +kernel)

theorem fact0Step289 : fact0D [111, 14, 47, 78] :=
  checkedStep (x := 56) (A := [78, 111, 112]) (B := [113, 14, 47, 78]) fact0Input57 fact0Step283 (by decide +kernel)

theorem fact0Step290 : fact0D [145, 14, 47, 110] :=
  checkedStep (x := 56) (A := [47, 145, 112, 14]) (B := [14, 47, 110, 113]) fact0Step278 fact0Step284 (by decide +kernel)

theorem fact0Step291 : fact0D [145, 46, 79, 110] :=
  checkedStep (x := 56) (A := [79, 145, 112, 46]) (B := [79, 110, 113]) fact0Step285 fact0Input137 (by decide +kernel)

theorem fact0Step292 : fact0D [42, 74, 106, 138] :=
  checkedStep (x := 68) (A := [42, 74, 106, 136]) (B := [137, 138]) fact0Step286 fact0Input70 (by decide +kernel)

theorem fact0Step293 : fact0D [43, 11, 106, 138] :=
  checkedStep (x := 68) (A := [43, 11, 106, 136]) (B := [137, 138]) fact0Step287 fact0Input70 (by decide +kernel)

theorem fact0Step294 : fact0D [107, 75, 43, 11] :=
  checkedStep (x := 52) (A := [43, 11, 104, 107]) (B := [75, 43, 11, 105]) fact0Step288 fact0Step282 (by decide +kernel)

theorem fact0Step295 : fact0D [14, 47, 142, 145] :=
  checkedStep (x := 55) (A := [145, 14, 47, 110]) (B := [111, 142, 145]) fact0Step290 fact0Input153 (by decide +kernel)

theorem fact0Step296 : fact0D [143, 14, 47, 110] :=
  checkedStep (x := 72) (A := [110, 143, 144]) (B := [145, 14, 47, 110]) fact0Input73 fact0Step290 (by decide +kernel)

theorem fact0Step297 : fact0D [143, 46, 79, 110] :=
  checkedStep (x := 72) (A := [110, 143, 144]) (B := [145, 46, 79, 110]) fact0Input73 fact0Step291 (by decide +kernel)

theorem fact0Step298 : fact0D [106, 138, 74, 77] :=
  checkedStep (x := 21) (A := [42, 74, 106, 138]) (B := [43, 74, 77]) fact0Step292 fact0Input119 (by decide +kernel)

theorem fact0Step299 : fact0D [106, 138, 42, 76] :=
  checkedStep (x := 37) (A := [42, 74, 106, 138]) (B := [42, 75, 76]) fact0Step292 fact0Input39 (by decide +kernel)

theorem fact0Step300 : fact0D [42, 138, 106, 109] :=
  checkedStep (x := 37) (A := [42, 74, 106, 138]) (B := [75, 106, 109]) fact0Step292 fact0Input135 (by decide +kernel)

theorem fact0Step301 : fact0D [43, 11, 138, 141] :=
  checkedStep (x := 53) (A := [43, 11, 106, 138]) (B := [107, 138, 141]) fact0Step293 fact0Input151 (by decide +kernel)

theorem fact0Step302 : fact0D [43, 11, 106, 140] :=
  checkedStep (x := 69) (A := [43, 11, 106, 138]) (B := [106, 139, 140]) fact0Step293 fact0Input71 (by decide +kernel)

theorem fact0Step303 : fact0D [13, 107, 75, 43] :=
  checkedStep (x := 5) (A := [10, 13]) (B := [107, 75, 43, 11]) fact0Input87 fact0Step294 (by decide +kernel)

theorem fact0Step304 : fact0D [44, 107, 75, 43] :=
  checkedStep (x := 5) (A := [10, 43, 44]) (B := [107, 75, 43, 11]) fact0Input23 fact0Step294 (by decide +kernel)

theorem fact0Step305 : fact0D [14, 47, 143, 108] :=
  checkedStep (x := 55) (A := [143, 14, 47, 110]) (B := [143, 108, 111]) fact0Step296 fact0Step121 (by decide +kernel)

theorem fact0Step306 : fact0D [109, 14, 47, 110] :=
  checkedStep (x := 71) (A := [109, 110, 142]) (B := [143, 14, 47, 110]) fact0Step96 fact0Step296 (by decide +kernel)

theorem fact0Step307 : fact0D [46, 79, 143, 108] :=
  checkedStep (x := 55) (A := [143, 46, 79, 110]) (B := [143, 108, 111]) fact0Step297 fact0Step121 (by decide +kernel)

theorem fact0Step308 : fact0D [138, 77, 106, 109] :=
  checkedStep (x := 37) (A := [106, 138, 74, 77]) (B := [75, 106, 109]) fact0Step298 fact0Input135 (by decide +kernel)

theorem fact0Step309 : fact0D [42, 76, 138, 141] :=
  checkedStep (x := 53) (A := [106, 138, 42, 76]) (B := [107, 138, 141]) fact0Step299 fact0Input151 (by decide +kernel)

theorem fact0Step310 : fact0D [42, 76, 106, 140] :=
  checkedStep (x := 69) (A := [106, 138, 42, 76]) (B := [106, 139, 140]) fact0Step299 fact0Input71 (by decide +kernel)

theorem fact0Step311 : fact0D [42, 109, 138, 141] :=
  checkedStep (x := 53) (A := [42, 138, 106, 109]) (B := [107, 138, 141]) fact0Step300 fact0Input151 (by decide +kernel)

theorem fact0Step312 : fact0D [13, 43, 138, 141] :=
  checkedStep (x := 5) (A := [10, 13]) (B := [43, 11, 138, 141]) fact0Input87 fact0Step301 (by decide +kernel)

theorem fact0Step313 : fact0D [44, 43, 138, 141] :=
  checkedStep (x := 5) (A := [10, 43, 44]) (B := [43, 11, 138, 141]) fact0Input23 fact0Step301 (by decide +kernel)

theorem fact0Step314 : fact0D [13, 43, 106, 140] :=
  checkedStep (x := 5) (A := [10, 13]) (B := [43, 11, 106, 140]) fact0Input87 fact0Step302 (by decide +kernel)

theorem fact0Step315 : fact0D [44, 43, 106, 140] :=
  checkedStep (x := 5) (A := [10, 43, 44]) (B := [43, 11, 106, 140]) fact0Input23 fact0Step302 (by decide +kernel)

theorem fact0Step316 : fact0D [45, 13, 107, 75] :=
  checkedStep (x := 21) (A := [13, 42, 45]) (B := [13, 107, 75, 43]) fact0Step107 fact0Step303 (by decide +kernel)

theorem fact0Step317 : fact0D [76, 44, 107, 75] :=
  checkedStep (x := 21) (A := [42, 75, 76]) (B := [44, 107, 75, 43]) fact0Input39 fact0Step304 (by decide +kernel)

theorem fact0Step318 : fact0D [141, 14, 47, 108] :=
  checkedStep (x := 71) (A := [141, 142]) (B := [14, 47, 143, 108]) fact0Input72 fact0Step305 (by decide +kernel)

theorem fact0Step319 : fact0D [109, 14, 47, 78] :=
  checkedStep (x := 55) (A := [109, 14, 47, 110]) (B := [111, 14, 47, 78]) fact0Step306 fact0Step289 (by decide +kernel)

theorem fact0Step320 : fact0D [77, 46, 143, 108] :=
  checkedStep (x := 39) (A := [77, 78, 108]) (B := [46, 79, 143, 108]) fact0Input40 fact0Step307 (by decide +kernel)

theorem fact0Step321 : fact0D [45, 46, 143, 108] :=
  checkedStep (x := 39) (A := [45, 46, 78, 108]) (B := [46, 79, 143, 108]) fact0Step89 fact0Step307 (by decide +kernel)

theorem fact0Step322 : fact0D [77, 109, 138, 141] :=
  checkedStep (x := 53) (A := [138, 77, 106, 109]) (B := [107, 138, 141]) fact0Step308 fact0Input151 (by decide +kernel)

theorem fact0Step323 : fact0D [45, 13, 138, 141] :=
  checkedStep (x := 21) (A := [13, 42, 45]) (B := [13, 43, 138, 141]) fact0Step107 fact0Step312 (by decide +kernel)

theorem fact0Step324 : fact0D [76, 44, 138, 141] :=
  checkedStep (x := 21) (A := [42, 76, 138, 141]) (B := [44, 43, 138, 141]) fact0Step309 fact0Step313 (by decide +kernel)

theorem fact0Step325 : fact0D [109, 44, 138, 141] :=
  checkedStep (x := 21) (A := [42, 109, 138, 141]) (B := [44, 43, 138, 141]) fact0Step311 fact0Step313 (by decide +kernel)

theorem fact0Step326 : fact0D [45, 13, 106, 140] :=
  checkedStep (x := 21) (A := [13, 42, 45]) (B := [13, 43, 106, 140]) fact0Step107 fact0Step314 (by decide +kernel)

theorem fact0Step327 : fact0D [76, 44, 106, 140] :=
  checkedStep (x := 21) (A := [42, 76, 106, 140]) (B := [44, 43, 106, 140]) fact0Step310 fact0Step315 (by decide +kernel)

theorem fact0Step328 : fact0D [108, 45, 13, 107] :=
  checkedStep (x := 37) (A := [74, 107, 108]) (B := [45, 13, 107, 75]) fact0Input55 fact0Step316 (by decide +kernel)

theorem fact0Step329 : fact0D [109, 45, 13, 75] :=
  checkedStep (x := 53) (A := [75, 106, 109]) (B := [45, 13, 107, 75]) fact0Input135 fact0Step316 (by decide +kernel)

theorem fact0Step330 : fact0D [108, 76, 44, 107] :=
  checkedStep (x := 37) (A := [74, 107, 108]) (B := [76, 44, 107, 75]) fact0Input55 fact0Step317 (by decide +kernel)

theorem fact0Step331 : fact0D [14, 47, 76, 109] :=
  checkedStep (x := 39) (A := [109, 14, 47, 78]) (B := [76, 79, 109]) fact0Step319 fact0Input120 (by decide +kernel)

theorem fact0Step332 : fact0D [143, 108, 44, 77] :=
  checkedStep (x := 23) (A := [77, 46, 143, 108]) (B := [44, 47, 77]) fact0Step320 fact0Input104 (by decide +kernel)

theorem fact0Step333 : fact0D [45, 14, 143, 108] :=
  checkedStep (x := 23) (A := [45, 46, 143, 108]) (B := [14, 47, 143, 108]) fact0Step321 fact0Step305 (by decide +kernel)

theorem fact0Step334 : fact0D [140, 108, 45, 13] :=
  checkedStep (x := 53) (A := [45, 13, 106, 140]) (B := [108, 45, 13, 107]) fact0Step326 fact0Step328 (by decide +kernel)

theorem fact0Step335 : fact0D [77, 109, 45, 13] :=
  checkedStep (x := 37) (A := [13, 45, 74, 77]) (B := [109, 45, 13, 75]) fact0Step145 fact0Step329 (by decide +kernel)

theorem fact0Step336 : fact0D [140, 108, 76, 44] :=
  checkedStep (x := 53) (A := [76, 44, 106, 140]) (B := [108, 76, 44, 107]) fact0Step327 fact0Step330 (by decide +kernel)

theorem fact0Step337 : fact0D [45, 14, 76, 109] :=
  checkedStep (x := 23) (A := [45, 46, 76]) (B := [14, 47, 76, 109]) fact0Input24 fact0Step331 (by decide +kernel)

theorem fact0Step338 : fact0D [141, 14, 47, 76] :=
  checkedStep (x := 54) (A := [141, 14, 47, 108]) (B := [14, 47, 76, 109]) fact0Step318 fact0Step331 (by decide +kernel)

theorem fact0Step339 : fact0D [141, 108, 44, 77] :=
  checkedStep (x := 71) (A := [141, 142]) (B := [143, 108, 44, 77]) fact0Input72 fact0Step332 (by decide +kernel)

theorem fact0Step340 : fact0D [143, 108, 12, 45] :=
  checkedStep (x := 7) (A := [45, 14, 143, 108]) (B := [12, 15, 45]) fact0Step333 fact0Input88 (by decide +kernel)

theorem fact0Step341 : fact0D [15, 140, 108, 45] :=
  checkedStep (x := 6) (A := [12, 15, 45]) (B := [140, 108, 45, 13]) fact0Input88 fact0Step334 (by decide +kernel)

theorem fact0Step342 : fact0D [15, 77, 109, 45] :=
  checkedStep (x := 6) (A := [12, 15, 45]) (B := [77, 109, 45, 13]) fact0Input88 fact0Step335 (by decide +kernel)

theorem fact0Step343 : fact0D [140, 108, 46, 76] :=
  checkedStep (x := 22) (A := [140, 108, 76, 44]) (B := [45, 46, 76]) fact0Step336 fact0Input24 (by decide +kernel)

theorem fact0Step344 : fact0D [140, 108, 44, 47] :=
  checkedStep (x := 38) (A := [140, 108, 76, 44]) (B := [44, 47, 77]) fact0Step336 fact0Input104 (by decide +kernel)

theorem fact0Step345 : fact0D [76, 109, 12, 45] :=
  checkedStep (x := 7) (A := [45, 14, 76, 109]) (B := [12, 15, 45]) fact0Step337 fact0Input88 (by decide +kernel)

theorem fact0Step346 : fact0D [45, 141, 14, 76] :=
  checkedStep (x := 23) (A := [45, 46, 76]) (B := [141, 14, 47, 76]) fact0Input24 fact0Step338 (by decide +kernel)

theorem fact0Step347 : fact0D [77, 44, 138, 141] :=
  checkedStep (x := 54) (A := [141, 108, 44, 77]) (B := [109, 44, 138, 141]) fact0Step339 fact0Step325 (by decide +kernel)

theorem fact0Step348 : fact0D [141, 108, 12, 45] :=
  checkedStep (x := 71) (A := [141, 142]) (B := [143, 108, 12, 45]) fact0Input72 fact0Step340 (by decide +kernel)

theorem fact0Step349 : fact0D [47, 15, 77, 109] :=
  checkedStep (x := 22) (A := [44, 47, 77]) (B := [15, 77, 109, 45]) fact0Input104 fact0Step342 (by decide +kernel)

theorem fact0Step350 : fact0D [140, 46, 78, 108] :=
  checkedStep (x := 38) (A := [140, 108, 46, 76]) (B := [77, 78, 108]) fact0Step343 fact0Input40 (by decide +kernel)

theorem fact0Step351 : fact0D [47, 15, 140, 108] :=
  checkedStep (x := 22) (A := [140, 108, 44, 47]) (B := [15, 140, 108, 45]) fact0Step344 fact0Step341 (by decide +kernel)

theorem fact0Step352 : fact0D [76, 109, 45, 10] :=
  checkedStep (x := 6) (A := [76, 109, 12, 45]) (B := [10, 13]) fact0Step345 fact0Input87 (by decide +kernel)

theorem fact0Step353 : fact0D [141, 76, 12, 45] :=
  checkedStep (x := 7) (A := [45, 141, 14, 76]) (B := [12, 15, 45]) fact0Step346 fact0Input88 (by decide +kernel)

theorem fact0Step354 : fact0D [44, 138, 141] :=
  checkedStep (x := 38) (A := [76, 44, 138, 141]) (B := [77, 44, 138, 141]) fact0Step324 fact0Step347 (by decide +kernel)

theorem fact0Step355 : fact0D [13, 138, 141] :=
  checkedStep (x := 22) (A := [44, 138, 141]) (B := [45, 13, 138, 141]) fact0Step354 fact0Step323 (by decide +kernel)

theorem fact0Step356 : fact0D [141, 108, 45, 10] :=
  checkedStep (x := 6) (A := [141, 108, 12, 45]) (B := [10, 13]) fact0Step348 fact0Input87 (by decide +kernel)

theorem fact0Step357 : fact0D [141, 108, 42, 45] :=
  checkedStep (x := 6) (A := [141, 108, 12, 45]) (B := [13, 42, 45]) fact0Step348 fact0Step107 (by decide +kernel)

theorem fact0Step358 : fact0D [108, 45, 138, 141] :=
  checkedStep (x := 6) (A := [141, 108, 12, 45]) (B := [13, 138, 141]) fact0Step348 fact0Step355 (by decide +kernel)

theorem fact0Step359 : fact0D [79, 47, 15, 109] :=
  checkedStep (x := 38) (A := [76, 79, 109]) (B := [47, 15, 77, 109]) fact0Input120 fact0Step349 (by decide +kernel)

theorem fact0Step360 : fact0D [46, 78, 110, 140] :=
  checkedStep (x := 54) (A := [140, 46, 78, 108]) (B := [109, 110, 140]) fact0Step350 fact0Input56 (by decide +kernel)

theorem fact0Step361 : fact0D [47, 15, 110, 140] :=
  checkedStep (x := 54) (A := [47, 15, 140, 108]) (B := [109, 110, 140]) fact0Step351 fact0Input56 (by decide +kernel)

theorem fact0Step362 : fact0D [47, 15, 108, 111] :=
  checkedStep (x := 70) (A := [47, 15, 140, 108]) (B := [108, 111, 141]) fact0Step351 fact0Input136 (by decide +kernel)

theorem fact0Step363 : fact0D [43, 76, 109, 10] :=
  checkedStep (x := 22) (A := [10, 43, 44]) (B := [76, 109, 45, 10]) fact0Input23 fact0Step352 (by decide +kernel)

theorem fact0Step364 : fact0D [76, 45, 138, 141] :=
  checkedStep (x := 6) (A := [141, 76, 12, 45]) (B := [13, 138, 141]) fact0Step353 fact0Step355 (by decide +kernel)

theorem fact0Step365 : fact0D [43, 141, 108, 10] :=
  checkedStep (x := 22) (A := [10, 43, 44]) (B := [141, 108, 45, 10]) fact0Input23 fact0Step356 (by decide +kernel)

theorem fact0Step366 : fact0D [77, 141, 108, 42] :=
  checkedStep (x := 22) (A := [141, 108, 44, 77]) (B := [141, 108, 42, 45]) fact0Step339 fact0Step357 (by decide +kernel)

theorem fact0Step367 : fact0D [108, 138, 141] :=
  checkedStep (x := 22) (A := [44, 138, 141]) (B := [108, 45, 138, 141]) fact0Step354 fact0Step358 (by decide +kernel)

theorem fact0Step368 : fact0D [77, 138, 141] :=
  checkedStep (x := 54) (A := [108, 138, 141]) (B := [77, 109, 138, 141]) fact0Step367 fact0Step322 (by decide +kernel)

theorem fact0Step369 : fact0D [46, 78, 110, 142] :=
  checkedStep (x := 70) (A := [46, 78, 110, 140]) (B := [141, 142]) fact0Step360 fact0Input72 (by decide +kernel)

theorem fact0Step370 : fact0D [47, 15, 110, 142] :=
  checkedStep (x := 70) (A := [47, 15, 110, 140]) (B := [141, 142]) fact0Step361 fact0Input72 (by decide +kernel)

theorem fact0Step371 : fact0D [111, 79, 47, 15] :=
  checkedStep (x := 54) (A := [47, 15, 108, 111]) (B := [79, 47, 15, 109]) fact0Step362 fact0Step359 (by decide +kernel)

theorem fact0Step372 : fact0D [109, 10, 43, 74] :=
  checkedStep (x := 38) (A := [43, 76, 109, 10]) (B := [43, 74, 77]) fact0Step363 fact0Input119 (by decide +kernel)

theorem fact0Step373 : fact0D [10, 43, 106, 109] :=
  checkedStep (x := 38) (A := [43, 76, 109, 10]) (B := [43, 77, 106, 109]) fact0Step363 fact0Step120 (by decide +kernel)

theorem fact0Step374 : fact0D [45, 138, 141] :=
  checkedStep (x := 38) (A := [76, 45, 138, 141]) (B := [77, 138, 141]) fact0Step364 fact0Step368 (by decide +kernel)

theorem fact0Step375 : fact0D [138, 141] :=
  checkedStep (x := 22) (A := [44, 138, 141]) (B := [45, 138, 141]) fact0Step354 fact0Step374 (by decide +kernel)

theorem fact0Step376 : fact0D [141, 136] :=
  checkedStep (x := 69) (A := [138, 141]) (B := [136, 139]) fact0Step375 fact0Input150 (by decide +kernel)

theorem fact0Step377 : fact0D [143, 138] :=
  checkedStep (x := 70) (A := [140, 143]) (B := [138, 141]) fact0Input152 fact0Step375 (by decide +kernel)

theorem fact0Step378 : fact0D [143, 136] :=
  checkedStep (x := 70) (A := [140, 143]) (B := [141, 136]) fact0Input152 fact0Step376 (by decide +kernel)

theorem fact0Step379 : fact0D [75, 141, 108, 42] :=
  checkedStep (x := 38) (A := [42, 75, 76]) (B := [77, 141, 108, 42]) fact0Input39 fact0Step366 (by decide +kernel)

theorem fact0Step380 : fact0D [110, 142, 46, 80] :=
  checkedStep (x := 39) (A := [46, 78, 110, 142]) (B := [46, 79, 80]) fact0Step369 fact0Input41 (by decide +kernel)

theorem fact0Step381 : fact0D [142, 145, 46, 110] :=
  checkedStep (x := 39) (A := [46, 78, 110, 142]) (B := [145, 46, 79, 110]) fact0Step369 fact0Step291 (by decide +kernel)

theorem fact0Step382 : fact0D [47, 15, 142, 145] :=
  checkedStep (x := 55) (A := [47, 15, 110, 142]) (B := [111, 142, 145]) fact0Step370 fact0Input153 (by decide +kernel)

theorem fact0Step383 : fact0D [47, 15, 110, 144] :=
  checkedStep (x := 71) (A := [47, 15, 110, 142]) (B := [110, 143, 144]) fact0Step370 fact0Input73 (by decide +kernel)

theorem fact0Step384 : fact0D [17, 111, 79, 47] :=
  checkedStep (x := 7) (A := [14, 17]) (B := [111, 79, 47, 15]) fact0Input89 fact0Step371 (by decide +kernel)

theorem fact0Step385 : fact0D [48, 111, 79, 47] :=
  checkedStep (x := 7) (A := [14, 47, 48]) (B := [111, 79, 47, 15]) fact0Input25 fact0Step371 (by decide +kernel)

theorem fact0Step386 : fact0D [107, 10, 43, 74] :=
  checkedStep (x := 54) (A := [74, 107, 108]) (B := [109, 10, 43, 74]) fact0Input55 fact0Step372 (by decide +kernel)

theorem fact0Step387 : fact0D [141, 10, 43, 106] :=
  checkedStep (x := 54) (A := [43, 141, 108, 10]) (B := [10, 43, 106, 109]) fact0Step365 fact0Step373 (by decide +kernel)

theorem fact0Step388 : fact0D [141, 42, 75, 106] :=
  checkedStep (x := 54) (A := [75, 141, 108, 42]) (B := [75, 106, 109]) fact0Step379 fact0Input135 (by decide +kernel)

theorem fact0Step389 : fact0D [46, 80, 110, 144] :=
  checkedStep (x := 71) (A := [110, 142, 46, 80]) (B := [110, 143, 144]) fact0Step380 fact0Input73 (by decide +kernel)

theorem fact0Step390 : fact0D [46, 142, 145] :=
  checkedStep (x := 55) (A := [142, 145, 46, 110]) (B := [111, 142, 145]) fact0Step381 fact0Input153 (by decide +kernel)

theorem fact0Step391 : fact0D [14, 142, 145] :=
  checkedStep (x := 23) (A := [46, 142, 145]) (B := [14, 47, 142, 145]) fact0Step390 fact0Step295 (by decide +kernel)

theorem fact0Step392 : fact0D [47, 142, 145] :=
  checkedStep (x := 7) (A := [14, 142, 145]) (B := [47, 15, 142, 145]) fact0Step391 fact0Step382 (by decide +kernel)

theorem fact0Step393 : fact0D [142, 145] :=
  checkedStep (x := 23) (A := [46, 142, 145]) (B := [47, 142, 145]) fact0Step390 fact0Step392 (by decide +kernel)

theorem fact0Step394 : fact0D [145, 140] :=
  checkedStep (x := 71) (A := [142, 145]) (B := [140, 143]) fact0Step393 fact0Input152 (by decide +kernel)

theorem fact0Step395 : fact0D [145, 138] :=
  checkedStep (x := 71) (A := [142, 145]) (B := [143, 138]) fact0Step393 fact0Step377 (by decide +kernel)

theorem fact0Step396 : fact0D [145, 136] :=
  checkedStep (x := 71) (A := [142, 145]) (B := [143, 136]) fact0Step393 fact0Step378 (by decide +kernel)

theorem fact0Step397 : fact0D [147, 142] :=
  checkedStep (x := 72) (A := [144, 147]) (B := [142, 145]) fact0Input154 fact0Step393 (by decide +kernel)

theorem fact0Step398 : fact0D [147, 140] :=
  checkedStep (x := 72) (A := [144, 147]) (B := [145, 140]) fact0Input154 fact0Step394 (by decide +kernel)

theorem fact0Step399 : fact0D [147, 138] :=
  checkedStep (x := 72) (A := [144, 147]) (B := [145, 138]) fact0Input154 fact0Step395 (by decide +kernel)

theorem fact0Step400 : fact0D [147, 136] :=
  checkedStep (x := 72) (A := [144, 147]) (B := [145, 136]) fact0Input154 fact0Step396 (by decide +kernel)

theorem fact0Step401 : fact0D [17, 47, 110, 144] :=
  checkedStep (x := 7) (A := [14, 17]) (B := [47, 15, 110, 144]) fact0Input89 fact0Step383 (by decide +kernel)

theorem fact0Step402 : fact0D [48, 47, 110, 144] :=
  checkedStep (x := 7) (A := [14, 47, 48]) (B := [47, 15, 110, 144]) fact0Input25 fact0Step383 (by decide +kernel)

theorem fact0Step403 : fact0D [49, 17, 111, 79] :=
  checkedStep (x := 23) (A := [17, 46, 49]) (B := [17, 111, 79, 47]) fact0Step108 fact0Step384 (by decide +kernel)

theorem fact0Step404 : fact0D [80, 48, 111, 79] :=
  checkedStep (x := 23) (A := [46, 79, 80]) (B := [48, 111, 79, 47]) fact0Input41 fact0Step385 (by decide +kernel)

theorem fact0Step405 : fact0D [139, 10, 43, 106] :=
  checkedStep (x := 70) (A := [106, 139, 140]) (B := [141, 10, 43, 106]) fact0Input71 fact0Step387 (by decide +kernel)

theorem fact0Step406 : fact0D [105, 10, 43, 106] :=
  checkedStep (x := 70) (A := [105, 106, 140]) (B := [141, 10, 43, 106]) fact0Step43 fact0Step387 (by decide +kernel)

theorem fact0Step407 : fact0D [139, 42, 75, 106] :=
  checkedStep (x := 70) (A := [106, 139, 140]) (B := [141, 42, 75, 106]) fact0Input71 fact0Step388 (by decide +kernel)

theorem fact0Step408 : fact0D [49, 17, 110, 144] :=
  checkedStep (x := 23) (A := [17, 46, 49]) (B := [17, 47, 110, 144]) fact0Step108 fact0Step401 (by decide +kernel)

theorem fact0Step409 : fact0D [80, 48, 110, 144] :=
  checkedStep (x := 23) (A := [46, 80, 110, 144]) (B := [48, 47, 110, 144]) fact0Step389 fact0Step402 (by decide +kernel)

theorem fact0Step410 : fact0D [112, 49, 17, 111] :=
  checkedStep (x := 39) (A := [78, 111, 112]) (B := [49, 17, 111, 79]) fact0Input57 fact0Step403 (by decide +kernel)

theorem fact0Step411 : fact0D [113, 49, 17, 79] :=
  checkedStep (x := 55) (A := [79, 110, 113]) (B := [49, 17, 111, 79]) fact0Input137 fact0Step403 (by decide +kernel)

theorem fact0Step412 : fact0D [112, 80, 48, 111] :=
  checkedStep (x := 39) (A := [78, 111, 112]) (B := [80, 48, 111, 79]) fact0Input57 fact0Step404 (by decide +kernel)

theorem fact0Step413 : fact0D [10, 43, 139, 104] :=
  checkedStep (x := 53) (A := [139, 10, 43, 106]) (B := [139, 104, 107]) fact0Step405 fact0Step119 (by decide +kernel)

theorem fact0Step414 : fact0D [105, 10, 43, 74] :=
  checkedStep (x := 53) (A := [105, 10, 43, 106]) (B := [107, 10, 43, 74]) fact0Step406 fact0Step386 (by decide +kernel)

theorem fact0Step415 : fact0D [42, 75, 139, 104] :=
  checkedStep (x := 53) (A := [139, 42, 75, 106]) (B := [139, 104, 107]) fact0Step407 fact0Step119 (by decide +kernel)

theorem fact0Step416 : fact0D [144, 112, 49, 17] :=
  checkedStep (x := 55) (A := [49, 17, 110, 144]) (B := [112, 49, 17, 111]) fact0Step408 fact0Step410 (by decide +kernel)

theorem fact0Step417 : fact0D [81, 113, 49, 17] :=
  checkedStep (x := 39) (A := [17, 49, 78, 81]) (B := [113, 49, 17, 79]) fact0Step146 fact0Step411 (by decide +kernel)

theorem fact0Step418 : fact0D [144, 112, 80, 48] :=
  checkedStep (x := 55) (A := [80, 48, 110, 144]) (B := [112, 80, 48, 111]) fact0Step409 fact0Step412 (by decide +kernel)

theorem fact0Step419 : fact0D [137, 10, 43, 104] :=
  checkedStep (x := 69) (A := [137, 138]) (B := [10, 43, 139, 104]) fact0Input70 fact0Step413 (by decide +kernel)

theorem fact0Step420 : fact0D [10, 43, 72, 105] :=
  checkedStep (x := 37) (A := [105, 10, 43, 74]) (B := [72, 75, 105]) fact0Step414 fact0Input118 (by decide +kernel)

theorem fact0Step421 : fact0D [73, 42, 139, 104] :=
  checkedStep (x := 37) (A := [73, 74, 104]) (B := [42, 75, 139, 104]) fact0Input38 fact0Step415 (by decide +kernel)

theorem fact0Step422 : fact0D [41, 42, 139, 104] :=
  checkedStep (x := 37) (A := [41, 42, 74, 104]) (B := [42, 75, 139, 104]) fact0Step88 fact0Step415 (by decide +kernel)

theorem fact0Step423 : fact0D [19, 144, 112, 49] :=
  checkedStep (x := 8) (A := [16, 19, 49]) (B := [144, 112, 49, 17]) fact0Input90 fact0Step416 (by decide +kernel)

theorem fact0Step424 : fact0D [19, 81, 113, 49] :=
  checkedStep (x := 8) (A := [16, 19, 49]) (B := [81, 113, 49, 17]) fact0Input90 fact0Step417 (by decide +kernel)

theorem fact0Step425 : fact0D [144, 112, 50, 80] :=
  checkedStep (x := 24) (A := [144, 112, 80, 48]) (B := [49, 50, 80]) fact0Step418 fact0Input26 (by decide +kernel)

theorem fact0Step426 : fact0D [144, 112, 48, 51] :=
  checkedStep (x := 40) (A := [144, 112, 80, 48]) (B := [48, 51, 81]) fact0Step418 fact0Input106 (by decide +kernel)

theorem fact0Step427 : fact0D [41, 10, 72, 105] :=
  checkedStep (x := 21) (A := [41, 42, 72]) (B := [10, 43, 72, 105]) fact0Input22 fact0Step420 (by decide +kernel)

theorem fact0Step428 : fact0D [137, 10, 43, 72] :=
  checkedStep (x := 52) (A := [137, 10, 43, 104]) (B := [10, 43, 72, 105]) fact0Step419 fact0Step420 (by decide +kernel)

theorem fact0Step429 : fact0D [139, 104, 40, 73] :=
  checkedStep (x := 21) (A := [73, 42, 139, 104]) (B := [40, 43, 73]) fact0Step421 fact0Input102 (by decide +kernel)

theorem fact0Step430 : fact0D [41, 10, 139, 104] :=
  checkedStep (x := 21) (A := [41, 42, 139, 104]) (B := [10, 43, 139, 104]) fact0Step422 fact0Step413 (by decide +kernel)

theorem fact0Step431 : fact0D [51, 19, 81, 113] :=
  checkedStep (x := 24) (A := [48, 51, 81]) (B := [19, 81, 113, 49]) fact0Input106 fact0Step424 (by decide +kernel)

theorem fact0Step432 : fact0D [144, 50, 82, 112] :=
  checkedStep (x := 40) (A := [144, 112, 50, 80]) (B := [81, 82, 112]) fact0Step425 fact0Input42 (by decide +kernel)

theorem fact0Step433 : fact0D [144, 50, 80, 83] :=
  checkedStep (x := 56) (A := [144, 112, 50, 80]) (B := [80, 83, 113]) fact0Step425 fact0Input122 (by decide +kernel)

theorem fact0Step434 : fact0D [51, 19, 144, 112] :=
  checkedStep (x := 24) (A := [144, 112, 48, 51]) (B := [19, 144, 112, 49]) fact0Step426 fact0Step423 (by decide +kernel)

theorem fact0Step435 : fact0D [72, 105, 8, 41] :=
  checkedStep (x := 5) (A := [41, 10, 72, 105]) (B := [8, 11, 41]) fact0Step427 fact0Input86 (by decide +kernel)

theorem fact0Step436 : fact0D [41, 137, 10, 72] :=
  checkedStep (x := 21) (A := [41, 42, 72]) (B := [137, 10, 43, 72]) fact0Input22 fact0Step428 (by decide +kernel)

theorem fact0Step437 : fact0D [137, 104, 40, 73] :=
  checkedStep (x := 69) (A := [137, 138]) (B := [139, 104, 40, 73]) fact0Input70 fact0Step429 (by decide +kernel)

theorem fact0Step438 : fact0D [139, 104, 8, 41] :=
  checkedStep (x := 5) (A := [41, 10, 139, 104]) (B := [8, 11, 41]) fact0Step430 fact0Input86 (by decide +kernel)

theorem fact0Step439 : fact0D [83, 51, 19, 113] :=
  checkedStep (x := 40) (A := [80, 83, 113]) (B := [51, 19, 81, 113]) fact0Input122 fact0Step431 (by decide +kernel)

theorem fact0Step440 : fact0D [50, 82, 114, 144] :=
  checkedStep (x := 56) (A := [144, 50, 82, 112]) (B := [113, 114, 144]) fact0Step432 fact0Input58 (by decide +kernel)

theorem fact0Step441 : fact0D [50, 82, 112, 146] :=
  checkedStep (x := 72) (A := [144, 50, 82, 112]) (B := [145, 146]) fact0Step432 fact0Input74 (by decide +kernel)

theorem fact0Step442 : fact0D [50, 80, 83] :=
  checkedStep (x := 72) (A := [144, 50, 80, 83]) (B := [145, 50, 80, 83]) fact0Step433 fact0Step238 (by decide +kernel)

theorem fact0Step443 : fact0D [51, 19, 114, 144] :=
  checkedStep (x := 56) (A := [51, 19, 144, 112]) (B := [113, 114, 144]) fact0Step434 fact0Input58 (by decide +kernel)

theorem fact0Step444 : fact0D [51, 19, 112, 146] :=
  checkedStep (x := 72) (A := [51, 19, 144, 112]) (B := [145, 146]) fact0Step434 fact0Input74 (by decide +kernel)

theorem fact0Step445 : fact0D [51, 19, 112, 115] :=
  checkedStep (x := 72) (A := [51, 19, 144, 112]) (B := [112, 115, 145]) fact0Step434 fact0Input138 (by decide +kernel)

theorem fact0Step446 : fact0D [72, 105, 41, 6] :=
  checkedStep (x := 4) (A := [72, 105, 8, 41]) (B := [6, 9]) fact0Step435 fact0Input85 (by decide +kernel)

theorem fact0Step447 : fact0D [39, 72, 105, 8] :=
  checkedStep (x := 20) (A := [39, 40, 8]) (B := [72, 105, 8, 41]) fact0Step83 fact0Step435 (by decide +kernel)

theorem fact0Step448 : fact0D [137, 72, 8, 41] :=
  checkedStep (x := 5) (A := [41, 137, 10, 72]) (B := [8, 11, 41]) fact0Step436 fact0Input86 (by decide +kernel)

theorem fact0Step449 : fact0D [73, 40, 134, 137] :=
  checkedStep (x := 52) (A := [137, 104, 40, 73]) (B := [105, 40, 134, 137]) fact0Step437 fact0Step263 (by decide +kernel)

theorem fact0Step450 : fact0D [73, 139, 104, 8] :=
  checkedStep (x := 20) (A := [139, 104, 40, 73]) (B := [139, 104, 8, 41]) fact0Step429 fact0Step438 (by decide +kernel)

theorem fact0Step451 : fact0D [137, 104, 8, 41] :=
  checkedStep (x := 69) (A := [137, 138]) (B := [139, 104, 8, 41]) fact0Input70 fact0Step438 (by decide +kernel)

theorem fact0Step452 : fact0D [50, 82, 114, 146] :=
  checkedStep (x := 72) (A := [50, 82, 114, 144]) (B := [145, 146]) fact0Step440 fact0Input74 (by decide +kernel)

theorem fact0Step453 : fact0D [51, 19, 114, 146] :=
  checkedStep (x := 72) (A := [51, 19, 114, 144]) (B := [145, 146]) fact0Step443 fact0Input74 (by decide +kernel)

theorem fact0Step454 : fact0D [146, 83, 51, 19] :=
  checkedStep (x := 56) (A := [51, 19, 112, 146]) (B := [83, 51, 19, 113]) fact0Step444 fact0Step439 (by decide +kernel)

theorem fact0Step455 : fact0D [115, 83, 51, 19] :=
  checkedStep (x := 56) (A := [51, 19, 112, 115]) (B := [83, 51, 19, 113]) fact0Step445 fact0Step439 (by decide +kernel)

theorem fact0Step456 : fact0D [39, 72, 105, 6] :=
  checkedStep (x := 20) (A := [6, 39, 40]) (B := [72, 105, 41, 6]) fact0Input21 fact0Step446 (by decide +kernel)

theorem fact0Step457 : fact0D [105, 8, 39, 70] :=
  checkedStep (x := 36) (A := [39, 72, 105, 8]) (B := [39, 70, 73]) fact0Step447 fact0Input117 (by decide +kernel)

theorem fact0Step458 : fact0D [8, 39, 102, 105] :=
  checkedStep (x := 36) (A := [39, 72, 105, 8]) (B := [39, 73, 102, 105]) fact0Step447 fact0Step118 (by decide +kernel)

theorem fact0Step459 : fact0D [72, 41, 134, 137] :=
  checkedStep (x := 4) (A := [137, 72, 8, 41]) (B := [41, 9, 134, 137]) fact0Step448 fact0Step252 (by decide +kernel)

theorem fact0Step460 : fact0D [71, 137, 72, 8] :=
  checkedStep (x := 20) (A := [71, 72, 40, 8]) (B := [137, 72, 8, 41]) fact0Step133 fact0Step448 (by decide +kernel)

theorem fact0Step461 : fact0D [40, 134, 137] :=
  checkedStep (x := 36) (A := [72, 40, 134, 137]) (B := [73, 40, 134, 137]) fact0Step261 fact0Step449 (by decide +kernel)

theorem fact0Step462 : fact0D [9, 134, 137] :=
  checkedStep (x := 20) (A := [40, 134, 137]) (B := [41, 9, 134, 137]) fact0Step461 fact0Step252 (by decide +kernel)

theorem fact0Step463 : fact0D [137, 73, 104, 8] :=
  checkedStep (x := 69) (A := [137, 138]) (B := [73, 139, 104, 8]) fact0Input70 fact0Step450 (by decide +kernel)

theorem fact0Step464 : fact0D [137, 104, 41, 6] :=
  checkedStep (x := 4) (A := [137, 104, 8, 41]) (B := [6, 9]) fact0Step451 fact0Input85 (by decide +kernel)

theorem fact0Step465 : fact0D [137, 104, 38, 41] :=
  checkedStep (x := 4) (A := [137, 104, 8, 41]) (B := [9, 38, 41]) fact0Step451 fact0Step106 (by decide +kernel)

theorem fact0Step466 : fact0D [104, 41, 134, 137] :=
  checkedStep (x := 4) (A := [137, 104, 8, 41]) (B := [9, 134, 137]) fact0Step451 fact0Step462 (by decide +kernel)

theorem fact0Step467 : fact0D [39, 137, 104, 8] :=
  checkedStep (x := 20) (A := [39, 40, 8]) (B := [137, 104, 8, 41]) fact0Step83 fact0Step451 (by decide +kernel)

theorem fact0Step468 : fact0D [114, 146, 50, 84] :=
  checkedStep (x := 41) (A := [50, 82, 114, 146]) (B := [50, 83, 84]) fact0Step452 fact0Input43 (by decide +kernel)

theorem fact0Step469 : fact0D [146, 149, 50, 114] :=
  checkedStep (x := 41) (A := [50, 82, 114, 146]) (B := [149, 50, 83, 114]) fact0Step452 fact0Step212 (by decide +kernel)

theorem fact0Step470 : fact0D [51, 19, 146, 149] :=
  checkedStep (x := 57) (A := [51, 19, 114, 146]) (B := [115, 146, 149]) fact0Step453 fact0Input155 (by decide +kernel)

theorem fact0Step471 : fact0D [51, 19, 114, 148] :=
  checkedStep (x := 73) (A := [51, 19, 114, 146]) (B := [114, 147, 148]) fact0Step453 fact0Input75 (by decide +kernel)

theorem fact0Step472 : fact0D [21, 146, 83, 51] :=
  checkedStep (x := 9) (A := [18, 21]) (B := [146, 83, 51, 19]) fact0Input91 fact0Step454 (by decide +kernel)

theorem fact0Step473 : fact0D [21, 115, 83, 51] :=
  checkedStep (x := 9) (A := [18, 21]) (B := [115, 83, 51, 19]) fact0Input91 fact0Step455 (by decide +kernel)

theorem fact0Step474 : fact0D [52, 115, 83, 51] :=
  checkedStep (x := 9) (A := [18, 51, 52]) (B := [115, 83, 51, 19]) fact0Input27 fact0Step455 (by decide +kernel)

theorem fact0Step475 : fact0D [6, 39, 102, 105] :=
  checkedStep (x := 36) (A := [39, 72, 105, 6]) (B := [39, 73, 102, 105]) fact0Step456 fact0Step118 (by decide +kernel)

theorem fact0Step476 : fact0D [103, 8, 39, 70] :=
  checkedStep (x := 52) (A := [70, 103, 104]) (B := [105, 8, 39, 70]) fact0Input53 fact0Step457 (by decide +kernel)

theorem fact0Step477 : fact0D [72, 134, 137] :=
  checkedStep (x := 20) (A := [40, 134, 137]) (B := [72, 41, 134, 137]) fact0Step461 fact0Step459 (by decide +kernel)

theorem fact0Step478 : fact0D [105, 134, 137] :=
  checkedStep (x := 36) (A := [72, 134, 137]) (B := [73, 105, 134, 137]) fact0Step477 fact0Step260 (by decide +kernel)

theorem fact0Step479 : fact0D [71, 137, 104, 8] :=
  checkedStep (x := 36) (A := [71, 137, 72, 8]) (B := [137, 73, 104, 8]) fact0Step460 fact0Step463 (by decide +kernel)

theorem fact0Step480 : fact0D [39, 137, 104, 6] :=
  checkedStep (x := 20) (A := [6, 39, 40]) (B := [137, 104, 41, 6]) fact0Input21 fact0Step464 (by decide +kernel)

theorem fact0Step481 : fact0D [73, 137, 104, 38] :=
  checkedStep (x := 20) (A := [137, 104, 40, 73]) (B := [137, 104, 38, 41]) fact0Step437 fact0Step465 (by decide +kernel)

theorem fact0Step482 : fact0D [41, 134, 137] :=
  checkedStep (x := 52) (A := [104, 41, 134, 137]) (B := [105, 134, 137]) fact0Step466 fact0Step478 (by decide +kernel)

theorem fact0Step483 : fact0D [134, 137] :=
  checkedStep (x := 20) (A := [40, 134, 137]) (B := [41, 134, 137]) fact0Step461 fact0Step482 (by decide +kernel)

theorem fact0Step484 : fact0D [137, 132] :=
  checkedStep (x := 67) (A := [134, 137]) (B := [132, 135]) fact0Step483 fact0Input148 (by decide +kernel)

theorem fact0Step485 : fact0D [147, 134] :=
  checkedStep (x := 68) (A := [147, 136]) (B := [134, 137]) fact0Step400 fact0Step483 (by decide +kernel)

theorem fact0Step486 : fact0D [147, 132] :=
  checkedStep (x := 68) (A := [147, 136]) (B := [137, 132]) fact0Step400 fact0Step484 (by decide +kernel)

theorem fact0Step487 : fact0D [137, 8, 39, 102] :=
  checkedStep (x := 52) (A := [39, 137, 104, 8]) (B := [8, 39, 102, 105]) fact0Step467 fact0Step458 (by decide +kernel)

theorem fact0Step488 : fact0D [50, 84, 114, 148] :=
  checkedStep (x := 73) (A := [114, 146, 50, 84]) (B := [114, 147, 148]) fact0Step468 fact0Input75 (by decide +kernel)

theorem fact0Step489 : fact0D [50, 146, 149] :=
  checkedStep (x := 57) (A := [146, 149, 50, 114]) (B := [115, 146, 149]) fact0Step469 fact0Input155 (by decide +kernel)

theorem fact0Step490 : fact0D [18, 146, 149] :=
  checkedStep (x := 25) (A := [50, 146, 149]) (B := [18, 51, 146, 149]) fact0Step489 fact0Step218 (by decide +kernel)

theorem fact0Step491 : fact0D [51, 146, 149] :=
  checkedStep (x := 9) (A := [18, 146, 149]) (B := [51, 19, 146, 149]) fact0Step490 fact0Step470 (by decide +kernel)

theorem fact0Step492 : fact0D [146, 149] :=
  checkedStep (x := 25) (A := [50, 146, 149]) (B := [51, 146, 149]) fact0Step489 fact0Step491 (by decide +kernel)

theorem fact0Step493 : fact0D [149, 142] :=
  checkedStep (x := 73) (A := [146, 149]) (B := [147, 142]) fact0Step492 fact0Step397 (by decide +kernel)

theorem fact0Step494 : fact0D [149, 140] :=
  checkedStep (x := 73) (A := [146, 149]) (B := [147, 140]) fact0Step492 fact0Step398 (by decide +kernel)

theorem fact0Step495 : fact0D [149, 138] :=
  checkedStep (x := 73) (A := [146, 149]) (B := [147, 138]) fact0Step492 fact0Step399 (by decide +kernel)

theorem fact0Step496 : fact0D [149, 136] :=
  checkedStep (x := 73) (A := [146, 149]) (B := [147, 136]) fact0Step492 fact0Step400 (by decide +kernel)

theorem fact0Step497 : fact0D [149, 134] :=
  checkedStep (x := 73) (A := [146, 149]) (B := [147, 134]) fact0Step492 fact0Step485 (by decide +kernel)

theorem fact0Step498 : fact0D [149, 132] :=
  checkedStep (x := 73) (A := [146, 149]) (B := [147, 132]) fact0Step492 fact0Step486 (by decide +kernel)

theorem fact0Step499 : fact0D [151, 146] :=
  checkedStep (x := 74) (A := [148, 151]) (B := [146, 149]) fact0Input156 fact0Step492 (by decide +kernel)

theorem fact0Step500 : fact0D [21, 51, 114, 148] :=
  checkedStep (x := 9) (A := [18, 21]) (B := [51, 19, 114, 148]) fact0Input91 fact0Step471 (by decide +kernel)

theorem fact0Step501 : fact0D [52, 51, 114, 148] :=
  checkedStep (x := 9) (A := [18, 51, 52]) (B := [51, 19, 114, 148]) fact0Input27 fact0Step471 (by decide +kernel)

theorem fact0Step502 : fact0D [84, 21, 146, 83] :=
  checkedStep (x := 25) (A := [50, 83, 84]) (B := [21, 146, 83, 51]) fact0Input43 fact0Step472 (by decide +kernel)

theorem fact0Step503 : fact0D [53, 21, 115, 83] :=
  checkedStep (x := 25) (A := [21, 50, 53]) (B := [21, 115, 83, 51]) fact0Step109 fact0Step473 (by decide +kernel)

theorem fact0Step504 : fact0D [84, 52, 115, 83] :=
  checkedStep (x := 25) (A := [50, 83, 84]) (B := [52, 115, 83, 51]) fact0Input43 fact0Step474 (by decide +kernel)

theorem fact0Step505 : fact0D [103, 39, 70, 37] :=
  checkedStep (x := 4) (A := [103, 8, 39, 70]) (B := [9, 37]) fact0Step476 fact0Step101 (by decide +kernel)

theorem fact0Step506 : fact0D [137, 8, 71, 102] :=
  checkedStep (x := 52) (A := [71, 137, 104, 8]) (B := [71, 102, 105]) fact0Step479 fact0Input133 (by decide +kernel)

theorem fact0Step507 : fact0D [137, 6, 39, 102] :=
  checkedStep (x := 52) (A := [39, 137, 104, 6]) (B := [6, 39, 102, 105]) fact0Step480 fact0Step475 (by decide +kernel)

theorem fact0Step508 : fact0D [71, 137, 104, 38] :=
  checkedStep (x := 36) (A := [38, 71, 72]) (B := [73, 137, 104, 38]) fact0Input37 fact0Step481 (by decide +kernel)

theorem fact0Step509 : fact0D [135, 8, 39, 102] :=
  checkedStep (x := 68) (A := [102, 135, 136]) (B := [137, 8, 39, 102]) fact0Input69 fact0Step487 (by decide +kernel)

theorem fact0Step510 : fact0D [53, 21, 114, 148] :=
  checkedStep (x := 25) (A := [21, 50, 53]) (B := [21, 51, 114, 148]) fact0Step109 fact0Step500 (by decide +kernel)

theorem fact0Step511 : fact0D [84, 52, 114, 148] :=
  checkedStep (x := 25) (A := [50, 84, 114, 148]) (B := [52, 51, 114, 148]) fact0Step488 fact0Step501 (by decide +kernel)

theorem fact0Step512 : fact0D [116, 53, 21, 115] :=
  checkedStep (x := 41) (A := [82, 115, 116]) (B := [53, 21, 115, 83]) fact0Input59 fact0Step503 (by decide +kernel)

theorem fact0Step513 : fact0D [85, 53, 21, 115] :=
  checkedStep (x := 41) (A := [21, 53, 82, 85]) (B := [53, 21, 115, 83]) fact0Step147 fact0Step503 (by decide +kernel)

theorem fact0Step514 : fact0D [116, 84, 52, 115] :=
  checkedStep (x := 41) (A := [82, 115, 116]) (B := [84, 52, 115, 83]) fact0Input59 fact0Step504 (by decide +kernel)

theorem fact0Step515 : fact0D [68, 103, 70, 37] :=
  checkedStep (x := 19) (A := [37, 38, 68]) (B := [103, 39, 70, 37]) fact0Input20 fact0Step505 (by decide +kernel)

theorem fact0Step516 : fact0D [135, 8, 71, 102] :=
  checkedStep (x := 68) (A := [102, 135, 136]) (B := [137, 8, 71, 102]) fact0Input69 fact0Step506 (by decide +kernel)

theorem fact0Step517 : fact0D [135, 6, 39, 102] :=
  checkedStep (x := 68) (A := [102, 135, 136]) (B := [137, 6, 39, 102]) fact0Input69 fact0Step507 (by decide +kernel)

theorem fact0Step518 : fact0D [137, 38, 71, 102] :=
  checkedStep (x := 52) (A := [71, 137, 104, 38]) (B := [71, 102, 105]) fact0Step508 fact0Input133 (by decide +kernel)

theorem fact0Step519 : fact0D [135, 39, 102, 37] :=
  checkedStep (x := 4) (A := [135, 8, 39, 102]) (B := [9, 37]) fact0Step509 fact0Step101 (by decide +kernel)

theorem fact0Step520 : fact0D [148, 116, 53, 21] :=
  checkedStep (x := 57) (A := [53, 21, 114, 148]) (B := [116, 53, 21, 115]) fact0Step510 fact0Step512 (by decide +kernel)

theorem fact0Step521 : fact0D [148, 85, 53, 21] :=
  checkedStep (x := 57) (A := [53, 21, 114, 148]) (B := [85, 53, 21, 115]) fact0Step510 fact0Step513 (by decide +kernel)

theorem fact0Step522 : fact0D [148, 116, 84, 52] :=
  checkedStep (x := 57) (A := [84, 52, 114, 148]) (B := [116, 84, 52, 115]) fact0Step511 fact0Step514 (by decide +kernel)

theorem fact0Step523 : fact0D [103, 37, 68, 101] :=
  checkedStep (x := 35) (A := [68, 103, 70, 37]) (B := [68, 71, 101]) fact0Step515 fact0Input116 (by decide +kernel)

theorem fact0Step524 : fact0D [37, 135, 103, 68] :=
  checkedStep (x := 35) (A := [68, 103, 70, 37]) (B := [135, 103, 68, 71]) fact0Step515 fact0Step151 (by decide +kernel)

theorem fact0Step525 : fact0D [135, 71, 102, 37] :=
  checkedStep (x := 4) (A := [135, 8, 71, 102]) (B := [9, 37]) fact0Step516 fact0Step101 (by decide +kernel)

theorem fact0Step526 : fact0D [135, 102, 39, 69] :=
  checkedStep (x := 3) (A := [135, 6, 39, 102]) (B := [39, 69, 7]) fact0Step517 fact0Step105 (by decide +kernel)

theorem fact0Step527 : fact0D [68, 135, 102, 37] :=
  checkedStep (x := 19) (A := [37, 38, 68]) (B := [135, 39, 102, 37]) fact0Input20 fact0Step519 (by decide +kernel)

theorem fact0Step528 : fact0D [53, 21, 118, 148] :=
  checkedStep (x := 58) (A := [148, 116, 53, 21]) (B := [117, 118, 148]) fact0Step520 fact0Input60 (by decide +kernel)

theorem fact0Step529 : fact0D [23, 148, 116, 53] :=
  checkedStep (x := 10) (A := [20, 23, 53]) (B := [148, 116, 53, 21]) fact0Input92 fact0Step520 (by decide +kernel)

theorem fact0Step530 : fact0D [86, 148, 116, 53] :=
  checkedStep (x := 10) (A := [116, 86, 20, 53]) (B := [148, 116, 53, 21]) fact0Step182 fact0Step520 (by decide +kernel)

theorem fact0Step531 : fact0D [85, 53, 21, 150] :=
  checkedStep (x := 74) (A := [148, 85, 53, 21]) (B := [149, 150]) fact0Step521 fact0Input76 (by decide +kernel)

theorem fact0Step532 : fact0D [23, 148, 85, 53] :=
  checkedStep (x := 10) (A := [20, 23, 53]) (B := [148, 85, 53, 21]) fact0Input92 fact0Step521 (by decide +kernel)

theorem fact0Step533 : fact0D [148, 52, 86, 116] :=
  checkedStep (x := 42) (A := [148, 116, 84, 52]) (B := [85, 86, 116]) fact0Step522 fact0Input44 (by decide +kernel)

theorem fact0Step534 : fact0D [148, 116, 52, 55] :=
  checkedStep (x := 42) (A := [148, 116, 84, 52]) (B := [52, 55, 85]) fact0Step522 fact0Input108 (by decide +kernel)

theorem fact0Step535 : fact0D [148, 116, 118, 52] :=
  checkedStep (x := 42) (A := [148, 116, 84, 52]) (B := [116, 118, 52, 85]) fact0Step522 fact0Step186 (by decide +kernel)

theorem fact0Step536 : fact0D [84, 52, 116, 119] :=
  checkedStep (x := 74) (A := [148, 116, 84, 52]) (B := [116, 119, 149]) fact0Step522 fact0Input140 (by decide +kernel)

theorem fact0Step537 : fact0D [132, 37, 68, 101] :=
  checkedStep (x := 51) (A := [101, 102, 132]) (B := [103, 37, 68, 101]) fact0Input52 fact0Step523 (by decide +kernel)

theorem fact0Step538 : fact0D [37, 135, 68] :=
  checkedStep (x := 51) (A := [68, 135, 102, 37]) (B := [37, 135, 103, 68]) fact0Step527 fact0Step524 (by decide +kernel)

theorem fact0Step539 : fact0D [133, 37, 68] :=
  checkedStep (x := 67) (A := [133, 134]) (B := [37, 135, 68]) fact0Input68 fact0Step538 (by decide +kernel)

theorem fact0Step540 : fact0D [35, 133, 68] :=
  checkedStep (x := 18) (A := [35, 36]) (B := [133, 37, 68]) fact0Step81 fact0Step539 (by decide +kernel)

theorem fact0Step541 : fact0D [67, 133, 68] :=
  checkedStep (x := 18) (A := [67, 68, 36]) (B := [133, 37, 68]) fact0Step87 fact0Step539 (by decide +kernel)

theorem fact0Step542 : fact0D [130, 133, 68] :=
  checkedStep (x := 18) (A := [68, 36, 130, 133]) (B := [133, 37, 68]) fact0Step198 fact0Step539 (by decide +kernel)

theorem fact0Step543 : fact0D [133, 35, 66] :=
  checkedStep (x := 34) (A := [35, 133, 68]) (B := [35, 66, 69]) fact0Step540 fact0Input115 (by decide +kernel)

theorem fact0Step544 : fact0D [101, 130, 133] :=
  checkedStep (x := 34) (A := [130, 133, 68]) (B := [69, 101, 130, 133]) fact0Step542 fact0Step200 (by decide +kernel)

theorem fact0Step545 : fact0D [53, 118, 148] :=
  checkedStep (x := 10) (A := [20, 53, 118, 148]) (B := [53, 21, 118, 148]) fact0Step197 fact0Step528 (by decide +kernel)

theorem fact0Step546 : fact0D [86, 148, 116] :=
  checkedStep (x := 26) (A := [148, 52, 86, 116]) (B := [86, 148, 116, 53]) fact0Step533 fact0Step530 (by decide +kernel)

theorem fact0Step547 : fact0D [86, 118, 148] :=
  checkedStep (x := 58) (A := [86, 148, 116]) (B := [117, 118, 148]) fact0Step546 fact0Input60 (by decide +kernel)

theorem fact0Step548 : fact0D [148, 54, 118] :=
  checkedStep (x := 43) (A := [86, 118, 148]) (B := [54, 87, 118]) fact0Step547 fact0Step171 (by decide +kernel)

theorem fact0Step549 : fact0D [86, 118, 150] :=
  checkedStep (x := 74) (A := [86, 118, 148]) (B := [149, 150]) fact0Step547 fact0Input76 (by decide +kernel)

theorem fact0Step550 : fact0D [54, 118, 150] :=
  checkedStep (x := 74) (A := [148, 54, 118]) (B := [149, 150]) fact0Step548 fact0Input76 (by decide +kernel)

theorem fact0Step551 : fact0D [150, 24, 118] :=
  checkedStep (x := 43) (A := [86, 118, 150]) (B := [24, 87, 118]) fact0Step549 fact0Step166 (by decide +kernel)

theorem fact0Step552 : fact0D [150, 86, 120] :=
  checkedStep (x := 59) (A := [86, 118, 150]) (B := [86, 119, 120]) fact0Step549 fact0Input61 (by decide +kernel)

theorem fact0Step553 : fact0D [150, 120, 54] :=
  checkedStep (x := 59) (A := [54, 118, 150]) (B := [119, 120, 54]) fact0Step550 fact0Step172 (by decide +kernel)

theorem fact0Step554 : fact0D [150, 120, 24] :=
  checkedStep (x := 59) (A := [150, 24, 118]) (B := [119, 120, 24]) fact0Step551 fact0Step167 (by decide +kernel)

theorem fact0Step555 : fact0D [152, 86, 120] :=
  checkedStep (x := 75) (A := [150, 86, 120]) (B := [151, 152, 86, 120]) fact0Step552 fact0Step99 (by decide +kernel)

theorem fact0Step556 : fact0D [152, 120, 54] :=
  checkedStep (x := 75) (A := [150, 120, 54]) (B := [151, 152, 120, 54]) fact0Step553 fact0Step176 (by decide +kernel)

theorem fact0Step557 : fact0D [152, 120, 24] :=
  checkedStep (x := 75) (A := [150, 120, 24]) (B := [151, 152, 120, 24]) fact0Step554 fact0Step170 (by decide +kernel)

theorem fact0Step558 : fact0D [152, 120, 26] :=
  checkedStep (x := 12) (A := [152, 120, 24]) (B := [25, 120, 26]) fact0Step557 fact0Step156 (by decide +kernel)

theorem fact0Step559 : fact0D [24, 122, 152] :=
  checkedStep (x := 60) (A := [152, 120, 24]) (B := [121, 122, 152]) fact0Step557 fact0Input62 (by decide +kernel)

theorem fact0Step560 : fact0D [152, 91, 24] :=
  checkedStep (x := 60) (A := [152, 120, 24]) (B := [121, 91, 24]) fact0Step557 fact0Step159 (by decide +kernel)

theorem fact0Step561 : fact0D [26, 122, 152] :=
  checkedStep (x := 60) (A := [152, 120, 26]) (B := [121, 122, 152]) fact0Step558 fact0Input62 (by decide +kernel)

theorem fact0Step562 : fact0D [24, 122, 154] :=
  checkedStep (x := 76) (A := [24, 122, 152]) (B := [153, 154]) fact0Step559 fact0Input78 (by decide +kernel)

theorem fact0Step563 : fact0D [91, 24, 154] :=
  checkedStep (x := 76) (A := [152, 91, 24]) (B := [153, 154]) fact0Step560 fact0Input78 (by decide +kernel)

theorem fact0Step564 : fact0D [123, 91, 24] :=
  checkedStep (x := 76) (A := [152, 91, 24]) (B := [123, 153, 91, 24]) fact0Step560 fact0Step163 (by decide +kernel)

theorem fact0Step565 : fact0D [26, 122, 154] :=
  checkedStep (x := 76) (A := [26, 122, 152]) (B := [153, 154]) fact0Step561 fact0Input78 (by decide +kernel)

theorem fact0Step566 : fact0D [122, 154, 28] :=
  checkedStep (x := 13) (A := [26, 122, 154]) (B := [27, 28]) fact0Step565 fact0Input15 (by decide +kernel)

theorem fact0Step567 : fact0D [26, 154, 157] :=
  checkedStep (x := 61) (A := [26, 122, 154]) (B := [123, 154, 157]) fact0Step565 fact0Input159 (by decide +kernel)

theorem fact0Step568 : fact0D [154, 124, 28] :=
  checkedStep (x := 61) (A := [122, 154, 28]) (B := [123, 124, 28]) fact0Step566 fact0Step98 (by decide +kernel)

theorem fact0Step569 : fact0D [156, 124, 28] :=
  checkedStep (x := 77) (A := [154, 124, 28]) (B := [155, 156, 124, 28]) fact0Step568 fact0Step141 (by decide +kernel)

theorem fact0Step570 : fact0D [28, 126, 156] :=
  checkedStep (x := 62) (A := [156, 124, 28]) (B := [125, 126, 156]) fact0Step569 fact0Input64 (by decide +kernel)

theorem fact0Step571 : fact0D [156, 95, 28] :=
  checkedStep (x := 62) (A := [156, 124, 28]) (B := [95, 125, 28]) fact0Step569 fact0Step113 (by decide +kernel)

theorem fact0Step572 : fact0D [28, 126, 158] :=
  checkedStep (x := 78) (A := [28, 126, 156]) (B := [157, 158]) fact0Step570 fact0Input80 (by decide +kernel)

theorem fact0Step573 : fact0D [95, 28, 158] :=
  checkedStep (x := 78) (A := [156, 95, 28]) (B := [157, 158]) fact0Step571 fact0Input80 (by decide +kernel)

theorem fact0Step574 : fact0D [116, 118, 148] :=
  checkedStep (x := 26) (A := [148, 116, 118, 52]) (B := [53, 118, 148]) fact0Step535 fact0Step545 (by decide +kernel)

theorem fact0Step575 : fact0D [118, 148] :=
  checkedStep (x := 58) (A := [116, 118, 148]) (B := [117, 118, 148]) fact0Step574 fact0Input60 (by decide +kernel)

theorem fact0Step576 : fact0D [118, 150] :=
  checkedStep (x := 74) (A := [118, 148]) (B := [149, 150]) fact0Step575 fact0Input76 (by decide +kernel)

theorem fact0Step577 : fact0D [150, 153] :=
  checkedStep (x := 59) (A := [118, 150]) (B := [119, 150, 153]) fact0Step576 fact0Input157 (by decide +kernel)

theorem fact0Step578 : fact0D [153, 148] :=
  checkedStep (x := 75) (A := [150, 153]) (B := [148, 151]) fact0Step577 fact0Input156 (by decide +kernel)

theorem fact0Step579 : fact0D [153, 146] :=
  checkedStep (x := 75) (A := [150, 153]) (B := [151, 146]) fact0Step577 fact0Step499 (by decide +kernel)

theorem fact0Step580 : fact0D [155, 150] :=
  checkedStep (x := 76) (A := [152, 155]) (B := [150, 153]) fact0Input158 fact0Step577 (by decide +kernel)

theorem fact0Step581 : fact0D [155, 148] :=
  checkedStep (x := 76) (A := [152, 155]) (B := [153, 148]) fact0Input158 fact0Step578 (by decide +kernel)

theorem fact0Step582 : fact0D [155, 146] :=
  checkedStep (x := 76) (A := [152, 155]) (B := [153, 146]) fact0Input158 fact0Step579 (by decide +kernel)

theorem fact0Step583 : fact0D [101, 37, 68] :=
  checkedStep (x := 66) (A := [132, 37, 68, 101]) (B := [133, 37, 68]) fact0Step537 fact0Step539 (by decide +kernel)

theorem fact0Step584 : fact0D [35, 101, 68] :=
  checkedStep (x := 18) (A := [35, 36]) (B := [101, 37, 68]) fact0Step81 fact0Step583 (by decide +kernel)

theorem fact0Step585 : fact0D [101, 35, 66] :=
  checkedStep (x := 34) (A := [35, 101, 68]) (B := [35, 66, 69]) fact0Step584 fact0Input115 (by decide +kernel)

theorem fact0Step586 : fact0D [35, 98, 101] :=
  checkedStep (x := 34) (A := [35, 101, 68]) (B := [35, 69, 98, 101]) fact0Step584 fact0Step116 (by decide +kernel)

theorem fact0Step587 : fact0D [99, 35, 66] :=
  checkedStep (x := 50) (A := [66, 99, 100]) (B := [101, 35, 66]) fact0Input51 fact0Step585 (by decide +kernel)

theorem fact0Step588 : fact0D [64, 99, 66] :=
  checkedStep (x := 17) (A := [34, 64]) (B := [99, 35, 66]) fact0Step80 fact0Step587 (by decide +kernel)

theorem fact0Step589 : fact0D [99, 64, 97] :=
  checkedStep (x := 33) (A := [64, 99, 66]) (B := [64, 67, 97]) fact0Step588 fact0Input114 (by decide +kernel)

theorem fact0Step590 : fact0D [131, 99, 64] :=
  checkedStep (x := 33) (A := [64, 99, 66]) (B := [131, 99, 64, 67]) fact0Step588 fact0Step150 (by decide +kernel)

theorem fact0Step591 : fact0D [128, 64, 97] :=
  checkedStep (x := 49) (A := [97, 98, 128]) (B := [99, 64, 97]) fact0Input50 fact0Step589 (by decide +kernel)

theorem fact0Step592 : fact0D [128, 97, 94] :=
  checkedStep (x := 32) (A := [128, 64, 97]) (B := [65, 94]) fact0Step591 fact0Step114 (by decide +kernel)

theorem fact0Step593 : fact0D [127, 128, 94] :=
  checkedStep (x := 48) (A := [94, 96, 127]) (B := [128, 97, 94]) fact0Input65 fact0Step592 (by decide +kernel)

theorem fact0Step594 : fact0D [94, 127, 158] :=
  checkedStep (x := 64) (A := [127, 128, 94]) (B := [127, 129, 158]) fact0Step593 fact0Input161 (by decide +kernel)

theorem fact0Step595 : fact0D [127, 28, 158] :=
  checkedStep (x := 47) (A := [94, 127, 158]) (B := [95, 28, 158]) fact0Step594 fact0Step573 (by decide +kernel)

theorem fact0Step596 : fact0D [94, 127, 156] :=
  checkedStep (x := 79) (A := [94, 127, 158]) (B := [156, 159]) fact0Step594 fact0Input160 (by decide +kernel)

theorem fact0Step597 : fact0D [28, 158] :=
  checkedStep (x := 63) (A := [28, 126, 158]) (B := [127, 28, 158]) fact0Step572 fact0Step595 (by decide +kernel)

theorem fact0Step598 : fact0D [158, 26] :=
  checkedStep (x := 14) (A := [28, 158]) (B := [26, 29]) fact0Step597 fact0Input95 (by decide +kernel)

theorem fact0Step599 : fact0D [26, 156] :=
  checkedStep (x := 79) (A := [158, 26]) (B := [156, 159]) fact0Step598 fact0Input160 (by decide +kernel)

theorem fact0Step600 : fact0D [26, 154] :=
  checkedStep (x := 78) (A := [26, 156]) (B := [26, 154, 157]) fact0Step599 fact0Step567 (by decide +kernel)

theorem fact0Step601 : fact0D [26, 152] :=
  checkedStep (x := 77) (A := [26, 154]) (B := [152, 155]) fact0Step600 fact0Input158 (by decide +kernel)

theorem fact0Step602 : fact0D [26, 150] :=
  checkedStep (x := 77) (A := [26, 154]) (B := [155, 150]) fact0Step600 fact0Step580 (by decide +kernel)

theorem fact0Step603 : fact0D [152, 24, 57] :=
  checkedStep (x := 13) (A := [26, 152]) (B := [24, 27, 57]) fact0Step601 fact0Input94 (by decide +kernel)

theorem fact0Step604 : fact0D [150, 24, 57] :=
  checkedStep (x := 13) (A := [26, 150]) (B := [24, 27, 57]) fact0Step602 fact0Input94 (by decide +kernel)

theorem fact0Step605 : fact0D [125, 94, 156] :=
  checkedStep (x := 63) (A := [125, 126, 156]) (B := [94, 127, 156]) fact0Input64 fact0Step596 (by decide +kernel)

theorem fact0Step606 : fact0D [152, 54, 57] :=
  checkedStep (x := 12) (A := [152, 24, 57]) (B := [25, 54, 57]) fact0Step603 fact0Step110 (by decide +kernel)

theorem fact0Step607 : fact0D [150, 57, 22] :=
  checkedStep (x := 12) (A := [150, 24, 57]) (B := [22, 25]) fact0Step604 fact0Input93 (by decide +kernel)

theorem fact0Step608 : fact0D [156, 92, 125] :=
  checkedStep (x := 47) (A := [125, 94, 156]) (B := [92, 95, 125]) fact0Step605 fact0Input128 (by decide +kernel)

theorem fact0Step609 : fact0D [55, 150, 22] :=
  checkedStep (x := 28) (A := [22, 55, 56]) (B := [150, 57, 22]) fact0Input29 fact0Step607 (by decide +kernel)

theorem fact0Step610 : fact0D [156, 125, 90] :=
  checkedStep (x := 46) (A := [156, 92, 125]) (B := [90, 93]) fact0Step608 fact0Step37 (by decide +kernel)

theorem fact0Step611 : fact0D [22, 55, 84] :=
  checkedStep (x := 75) (A := [55, 150, 22]) (B := [151, 22, 55, 84]) fact0Step609 fact0Step187 (by decide +kernel)

theorem fact0Step612 : fact0D [123, 156, 90] :=
  checkedStep (x := 62) (A := [90, 123, 124]) (B := [156, 125, 90]) fact0Input63 fact0Step610 (by decide +kernel)

theorem fact0Step613 : fact0D [53, 22, 84] :=
  checkedStep (x := 27) (A := [53, 54, 84]) (B := [22, 55, 84]) fact0Input28 fact0Step611 (by decide +kernel)

theorem fact0Step614 : fact0D [90, 123, 154] :=
  checkedStep (x := 78) (A := [123, 156, 90]) (B := [123, 154, 157]) fact0Step612 fact0Input159 (by decide +kernel)

theorem fact0Step615 : fact0D [84, 20, 53] :=
  checkedStep (x := 11) (A := [53, 22, 84]) (B := [20, 23, 53]) fact0Step613 fact0Input92 (by decide +kernel)

theorem fact0Step616 : fact0D [123, 24, 154] :=
  checkedStep (x := 45) (A := [90, 123, 154]) (B := [91, 24, 154]) fact0Step614 fact0Step563 (by decide +kernel)

theorem fact0Step617 : fact0D [90, 123, 152] :=
  checkedStep (x := 77) (A := [90, 123, 154]) (B := [152, 155]) fact0Step614 fact0Input158 (by decide +kernel)

theorem fact0Step618 : fact0D [83, 84, 20] :=
  checkedStep (x := 26) (A := [83, 84, 52, 20]) (B := [84, 20, 53]) fact0Step134 fact0Step615 (by decide +kernel)

theorem fact0Step619 : fact0D [24, 154] :=
  checkedStep (x := 61) (A := [24, 122, 154]) (B := [123, 24, 154]) fact0Step562 fact0Step616 (by decide +kernel)

theorem fact0Step620 : fact0D [154, 22] :=
  checkedStep (x := 12) (A := [24, 154]) (B := [22, 25]) fact0Step619 fact0Input93 (by decide +kernel)

theorem fact0Step621 : fact0D [22, 150] :=
  checkedStep (x := 77) (A := [154, 22]) (B := [155, 150]) fact0Step620 fact0Step580 (by decide +kernel)

theorem fact0Step622 : fact0D [22, 148] :=
  checkedStep (x := 77) (A := [154, 22]) (B := [155, 148]) fact0Step620 fact0Step581 (by decide +kernel)

theorem fact0Step623 : fact0D [22, 146] :=
  checkedStep (x := 77) (A := [154, 22]) (B := [155, 146]) fact0Step620 fact0Step582 (by decide +kernel)

theorem fact0Step624 : fact0D [150, 20, 53] :=
  checkedStep (x := 11) (A := [22, 150]) (B := [20, 23, 53]) fact0Step621 fact0Input92 (by decide +kernel)

theorem fact0Step625 : fact0D [148, 116, 53] :=
  checkedStep (x := 11) (A := [22, 148]) (B := [23, 148, 116, 53]) fact0Step622 fact0Step529 (by decide +kernel)

theorem fact0Step626 : fact0D [148, 85, 53] :=
  checkedStep (x := 11) (A := [22, 148]) (B := [23, 148, 85, 53]) fact0Step622 fact0Step532 (by decide +kernel)

theorem fact0Step627 : fact0D [146, 51, 18] :=
  checkedStep (x := 11) (A := [22, 146]) (B := [51, 23, 18]) fact0Step623 fact0Step13 (by decide +kernel)

theorem fact0Step628 : fact0D [121, 90, 152] :=
  checkedStep (x := 61) (A := [121, 122, 152]) (B := [90, 123, 152]) fact0Input62 fact0Step617 (by decide +kernel)

theorem fact0Step629 : fact0D [84, 146, 83] :=
  checkedStep (x := 10) (A := [83, 84, 20]) (B := [84, 21, 146, 83]) fact0Step618 fact0Step502 (by decide +kernel)

theorem fact0Step630 : fact0D [85, 53, 150] :=
  checkedStep (x := 10) (A := [150, 20, 53]) (B := [85, 53, 21, 150]) fact0Step624 fact0Step531 (by decide +kernel)

theorem fact0Step631 : fact0D [53, 116, 119] :=
  checkedStep (x := 74) (A := [148, 116, 53]) (B := [116, 119, 149]) fact0Step625 fact0Input140 (by decide +kernel)

theorem fact0Step632 : fact0D [84, 148, 116] :=
  checkedStep (x := 26) (A := [148, 116, 84, 52]) (B := [148, 116, 53]) fact0Step522 fact0Step625 (by decide +kernel)

theorem fact0Step633 : fact0D [55, 148, 116] :=
  checkedStep (x := 26) (A := [148, 116, 52, 55]) (B := [148, 116, 53]) fact0Step534 fact0Step625 (by decide +kernel)

theorem fact0Step634 : fact0D [55, 148, 85] :=
  checkedStep (x := 26) (A := [52, 55, 85]) (B := [148, 85, 53]) fact0Input108 fact0Step626 (by decide +kernel)

theorem fact0Step635 : fact0D [51, 112, 146] :=
  checkedStep (x := 9) (A := [146, 51, 18]) (B := [51, 19, 112, 146]) fact0Step627 fact0Step444 (by decide +kernel)

theorem fact0Step636 : fact0D [146, 83, 51] :=
  checkedStep (x := 9) (A := [146, 51, 18]) (B := [146, 83, 51, 19]) fact0Step627 fact0Step454 (by decide +kernel)

theorem fact0Step637 : fact0D [152, 88, 121] :=
  checkedStep (x := 45) (A := [121, 90, 152]) (B := [88, 91, 121]) fact0Step628 fact0Input126 (by decide +kernel)

theorem fact0Step638 : fact0D [152, 121, 56] :=
  checkedStep (x := 45) (A := [121, 90, 152]) (B := [121, 91, 56]) fact0Step628 fact0Step149 (by decide +kernel)

theorem fact0Step639 : fact0D [55, 85, 150] :=
  checkedStep (x := 26) (A := [52, 55, 85]) (B := [85, 53, 150]) fact0Input108 fact0Step630 (by decide +kernel)

theorem fact0Step640 : fact0D [84, 116, 119] :=
  checkedStep (x := 26) (A := [84, 52, 116, 119]) (B := [53, 116, 119]) fact0Step536 fact0Step631 (by decide +kernel)

theorem fact0Step641 : fact0D [148, 84, 87] :=
  checkedStep (x := 58) (A := [84, 148, 116]) (B := [84, 87, 117]) fact0Step632 fact0Input124 (by decide +kernel)

theorem fact0Step642 : fact0D [55, 116, 150] :=
  checkedStep (x := 74) (A := [55, 148, 116]) (B := [149, 150]) fact0Step633 fact0Input76 (by decide +kernel)

theorem fact0Step643 : fact0D [82, 112, 146] :=
  checkedStep (x := 25) (A := [50, 82, 112, 146]) (B := [51, 112, 146]) fact0Step441 fact0Step635 (by decide +kernel)

theorem fact0Step644 : fact0D [80, 146, 83] :=
  checkedStep (x := 25) (A := [50, 80, 83]) (B := [146, 83, 51]) fact0Step442 fact0Step636 (by decide +kernel)

theorem fact0Step645 : fact0D [86, 152, 88] :=
  checkedStep (x := 60) (A := [152, 86, 120]) (B := [152, 88, 121]) fact0Step555 fact0Step637 (by decide +kernel)

theorem fact0Step646 : fact0D [121, 152, 54] :=
  checkedStep (x := 28) (A := [152, 121, 56]) (B := [152, 54, 57]) fact0Step638 fact0Step606 (by decide +kernel)

theorem fact0Step647 : fact0D [119, 84, 87] :=
  checkedStep (x := 58) (A := [84, 116, 119]) (B := [84, 87, 117]) fact0Step640 fact0Input124 (by decide +kernel)

theorem fact0Step648 : fact0D [115, 80, 83] :=
  checkedStep (x := 73) (A := [80, 146, 83]) (B := [147, 115, 80, 83]) fact0Step644 fact0Step154 (by decide +kernel)

theorem fact0Step649 : fact0D [152, 55, 86] :=
  checkedStep (x := 44) (A := [86, 152, 88]) (B := [55, 86, 89]) fact0Step645 fact0Input125 (by decide +kernel)

theorem fact0Step650 : fact0D [152, 54] :=
  checkedStep (x := 60) (A := [152, 120, 54]) (B := [121, 152, 54]) fact0Step556 fact0Step646 (by decide +kernel)

theorem fact0Step651 : fact0D [54, 150] :=
  checkedStep (x := 76) (A := [152, 54]) (B := [150, 153]) fact0Step650 fact0Step577 (by decide +kernel)

theorem fact0Step652 : fact0D [54, 148] :=
  checkedStep (x := 76) (A := [152, 54]) (B := [153, 148]) fact0Step650 fact0Step578 (by decide +kernel)

theorem fact0Step653 : fact0D [85, 150] :=
  checkedStep (x := 27) (A := [54, 150]) (B := [55, 85, 150]) fact0Step651 fact0Step639 (by decide +kernel)

theorem fact0Step654 : fact0D [116, 150] :=
  checkedStep (x := 27) (A := [54, 150]) (B := [55, 116, 150]) fact0Step651 fact0Step642 (by decide +kernel)

theorem fact0Step655 : fact0D [148, 85] :=
  checkedStep (x := 27) (A := [54, 148]) (B := [55, 148, 85]) fact0Step652 fact0Step634 (by decide +kernel)

theorem fact0Step656 : fact0D [85, 146] :=
  checkedStep (x := 75) (A := [85, 150]) (B := [151, 146]) fact0Step653 fact0Step499 (by decide +kernel)

theorem fact0Step657 : fact0D [116, 119] :=
  checkedStep (x := 75) (A := [116, 150]) (B := [151, 116, 119]) fact0Step654 fact0Step125 (by decide +kernel)

theorem fact0Step658 : fact0D [87, 148] :=
  checkedStep (x := 42) (A := [148, 84, 87]) (B := [148, 85]) fact0Step641 fact0Step655 (by decide +kernel)

theorem fact0Step659 : fact0D [83, 146] :=
  checkedStep (x := 42) (A := [84, 146, 83]) (B := [85, 146]) fact0Step629 fact0Step656 (by decide +kernel)

theorem fact0Step660 : fact0D [112, 146] :=
  checkedStep (x := 41) (A := [82, 112, 146]) (B := [83, 146]) fact0Step643 fact0Step659 (by decide +kernel)

theorem fact0Step661 : fact0D [112, 115] :=
  checkedStep (x := 73) (A := [112, 146]) (B := [147, 112, 115]) fact0Step660 fact0Step123 (by decide +kernel)

theorem fact0Step662 : fact0D [152, 86] :=
  checkedStep (x := 27) (A := [152, 54]) (B := [152, 55, 86]) fact0Step650 fact0Step649 (by decide +kernel)

theorem fact0Step663 : fact0D [152, 148] :=
  checkedStep (x := 43) (A := [152, 86]) (B := [87, 148]) fact0Step662 fact0Step658 (by decide +kernel)

theorem fact0Step664 : fact0D [148] :=
  checkedStep (x := 76) (A := [152, 148]) (B := [153, 148]) fact0Step663 fact0Step578 (by decide +kernel)

theorem fact0Step665 : fact0D [142] :=
  checkedStep (x := 74) (A := [148]) (B := [149, 142]) fact0Step664 fact0Step493 (by decide +kernel)

theorem fact0Step666 : fact0D [140] :=
  checkedStep (x := 74) (A := [148]) (B := [149, 140]) fact0Step664 fact0Step494 (by decide +kernel)

theorem fact0Step667 : fact0D [138] :=
  checkedStep (x := 74) (A := [148]) (B := [149, 138]) fact0Step664 fact0Step495 (by decide +kernel)

theorem fact0Step668 : fact0D [136] :=
  checkedStep (x := 74) (A := [148]) (B := [149, 136]) fact0Step664 fact0Step496 (by decide +kernel)

theorem fact0Step669 : fact0D [134] :=
  checkedStep (x := 74) (A := [148]) (B := [149, 134]) fact0Step664 fact0Step497 (by decide +kernel)

theorem fact0Step670 : fact0D [132] :=
  checkedStep (x := 74) (A := [148]) (B := [149, 132]) fact0Step664 fact0Step498 (by decide +kernel)

theorem fact0Step671 : fact0D [108, 111] :=
  checkedStep (x := 71) (A := [142]) (B := [143, 108, 111]) fact0Step665 fact0Step121 (by decide +kernel)

theorem fact0Step672 : fact0D [111, 76, 79] :=
  checkedStep (x := 71) (A := [142]) (B := [143, 111, 76, 79]) fact0Step665 fact0Step153 (by decide +kernel)

theorem fact0Step673 : fact0D [104, 107] :=
  checkedStep (x := 70) (A := [140]) (B := [141, 104, 107]) fact0Step666 fact0Step41 (by decide +kernel)

theorem fact0Step674 : fact0D [107, 72, 75] :=
  checkedStep (x := 69) (A := [138]) (B := [139, 107, 72, 75]) fact0Step667 fact0Step152 (by decide +kernel)

theorem fact0Step675 : fact0D [38, 71, 102] :=
  checkedStep (x := 68) (A := [136]) (B := [137, 38, 71, 102]) fact0Step668 fact0Step518 (by decide +kernel)

theorem fact0Step676 : fact0D [100, 103] :=
  checkedStep (x := 67) (A := [134]) (B := [135, 100, 103]) fact0Step669 fact0Step117 (by decide +kernel)

theorem fact0Step677 : fact0D [37, 68] :=
  checkedStep (x := 67) (A := [134]) (B := [37, 135, 68]) fact0Step669 fact0Step538 (by decide +kernel)

theorem fact0Step678 : fact0D [103, 68, 71] :=
  checkedStep (x := 67) (A := [134]) (B := [135, 103, 68, 71]) fact0Step669 fact0Step151 (by decide +kernel)

theorem fact0Step679 : fact0D [71, 102, 37] :=
  checkedStep (x := 67) (A := [134]) (B := [135, 71, 102, 37]) fact0Step669 fact0Step525 (by decide +kernel)

theorem fact0Step680 : fact0D [102, 39, 69] :=
  checkedStep (x := 67) (A := [134]) (B := [135, 102, 39, 69]) fact0Step669 fact0Step526 (by decide +kernel)

theorem fact0Step681 : fact0D [99, 130] :=
  checkedStep (x := 66) (A := [132]) (B := [99, 130, 133]) fact0Step670 fact0Input147 (by decide +kernel)

theorem fact0Step682 : fact0D [67, 68] :=
  checkedStep (x := 66) (A := [132]) (B := [67, 133, 68]) fact0Step670 fact0Step541 (by decide +kernel)

theorem fact0Step683 : fact0D [130, 68] :=
  checkedStep (x := 66) (A := [132]) (B := [130, 133, 68]) fact0Step670 fact0Step542 (by decide +kernel)

theorem fact0Step684 : fact0D [35, 66] :=
  checkedStep (x := 66) (A := [132]) (B := [133, 35, 66]) fact0Step670 fact0Step543 (by decide +kernel)

theorem fact0Step685 : fact0D [101, 130] :=
  checkedStep (x := 66) (A := [132]) (B := [101, 130, 133]) fact0Step670 fact0Step544 (by decide +kernel)

theorem fact0Step686 : fact0D [37, 70, 100] :=
  checkedStep (x := 34) (A := [37, 68]) (B := [69, 70, 100]) fact0Step677 fact0Input36 (by decide +kernel)

theorem fact0Step687 : fact0D [99, 128] :=
  checkedStep (x := 65) (A := [99, 130]) (B := [128, 131]) fact0Step681 fact0Input146 (by decide +kernel)

theorem fact0Step688 : fact0D [96, 99] :=
  checkedStep (x := 65) (A := [99, 130]) (B := [131, 96, 99]) fact0Step681 fact0Step115 (by decide +kernel)

theorem fact0Step689 : fact0D [99, 64] :=
  checkedStep (x := 65) (A := [99, 130]) (B := [131, 99, 64]) fact0Step681 fact0Step590 (by decide +kernel)

theorem fact0Step690 : fact0D [64, 66] :=
  checkedStep (x := 17) (A := [34, 64]) (B := [35, 66]) fact0Step80 fact0Step684 (by decide +kernel)

theorem fact0Step691 : fact0D [96, 66] :=
  checkedStep (x := 17) (A := [34, 66, 96]) (B := [35, 66]) fact0Step86 fact0Step684 (by decide +kernel)

theorem fact0Step692 : fact0D [97, 128] :=
  checkedStep (x := 49) (A := [97, 98, 128]) (B := [99, 128]) fact0Input50 fact0Step687 (by decide +kernel)

theorem fact0Step693 : fact0D [64, 97] :=
  checkedStep (x := 33) (A := [64, 66]) (B := [64, 67, 97]) fact0Step690 fact0Input114 (by decide +kernel)

theorem fact0Step694 : fact0D [97, 127, 158] :=
  checkedStep (x := 64) (A := [97, 128]) (B := [127, 129, 158]) fact0Step692 fact0Input161 (by decide +kernel)

theorem fact0Step695 : fact0D [97, 126] :=
  checkedStep (x := 32) (A := [64, 97]) (B := [65, 97, 126]) fact0Step693 fact0Step128 (by decide +kernel)

theorem fact0Step696 : fact0D [38, 71, 100] :=
  checkedStep (x := 51) (A := [38, 71, 102]) (B := [100, 103]) fact0Step675 fact0Step676 (by decide +kernel)

theorem fact0Step697 : fact0D [71, 37, 100] :=
  checkedStep (x := 51) (A := [71, 102, 37]) (B := [100, 103]) fact0Step679 fact0Step676 (by decide +kernel)

theorem fact0Step698 : fact0D [39, 69, 100] :=
  checkedStep (x := 51) (A := [102, 39, 69]) (B := [100, 103]) fact0Step680 fact0Step676 (by decide +kernel)

theorem fact0Step699 : fact0D [97, 158] :=
  checkedStep (x := 63) (A := [97, 126]) (B := [97, 127, 158]) fact0Step695 fact0Step694 (by decide +kernel)

theorem fact0Step700 : fact0D [97, 156] :=
  checkedStep (x := 79) (A := [97, 158]) (B := [156, 159]) fact0Step699 fact0Input160 (by decide +kernel)

theorem fact0Step701 : fact0D [69, 38, 100] :=
  checkedStep (x := 35) (A := [69, 70, 100]) (B := [38, 71, 100]) fact0Input36 fact0Step696 (by decide +kernel)

theorem fact0Step702 : fact0D [37, 100] :=
  checkedStep (x := 35) (A := [37, 70, 100]) (B := [71, 37, 100]) fact0Step686 fact0Step697 (by decide +kernel)

theorem fact0Step703 : fact0D [35, 100] :=
  checkedStep (x := 18) (A := [35, 36]) (B := [37, 100]) fact0Step81 fact0Step702 (by decide +kernel)

theorem fact0Step704 : fact0D [35, 98] :=
  checkedStep (x := 50) (A := [35, 100]) (B := [35, 98, 101]) fact0Step703 fact0Step586 (by decide +kernel)

theorem fact0Step705 : fact0D [35, 64] :=
  checkedStep (x := 49) (A := [35, 98]) (B := [99, 64]) fact0Step704 fact0Step689 (by decide +kernel)

theorem fact0Step706 : fact0D [64] :=
  checkedStep (x := 17) (A := [34, 64]) (B := [35, 64]) fact0Step80 fact0Step705 (by decide +kernel)

theorem fact0Step707 : fact0D [94] :=
  checkedStep (x := 32) (A := [64]) (B := [65, 94]) fact0Step706 fact0Step114 (by decide +kernel)

theorem fact0Step708 : fact0D [92, 125] :=
  checkedStep (x := 47) (A := [94]) (B := [92, 95, 125]) fact0Step707 fact0Input128 (by decide +kernel)

theorem fact0Step709 : fact0D [123, 90] :=
  checkedStep (x := 47) (A := [94]) (B := [123, 95, 90]) fact0Step707 fact0Step39 (by decide +kernel)

theorem fact0Step710 : fact0D [125, 90] :=
  checkedStep (x := 46) (A := [92, 125]) (B := [90, 93]) fact0Step708 fact0Step37 (by decide +kernel)

theorem fact0Step711 : fact0D [122, 125] :=
  checkedStep (x := 46) (A := [92, 125]) (B := [93, 122, 125]) fact0Step708 fact0Step126 (by decide +kernel)

theorem fact0Step712 : fact0D [123, 24] :=
  checkedStep (x := 45) (A := [123, 90]) (B := [123, 91, 24]) fact0Step709 fact0Step564 (by decide +kernel)

theorem fact0Step713 : fact0D [123, 22] :=
  checkedStep (x := 12) (A := [123, 24]) (B := [22, 25]) fact0Step712 fact0Input93 (by decide +kernel)

theorem fact0Step714 : fact0D [125, 24] :=
  checkedStep (x := 61) (A := [122, 125]) (B := [123, 24]) fact0Step711 fact0Step712 (by decide +kernel)

theorem fact0Step715 : fact0D [125, 22] :=
  checkedStep (x := 61) (A := [122, 125]) (B := [123, 22]) fact0Step711 fact0Step713 (by decide +kernel)

theorem fact0Step716 : fact0D [69, 100] :=
  checkedStep (x := 19) (A := [69, 38, 100]) (B := [39, 69, 100]) fact0Step701 fact0Step698 (by decide +kernel)

theorem fact0Step717 : fact0D [69, 130] :=
  checkedStep (x := 50) (A := [69, 100]) (B := [101, 130]) fact0Step716 fact0Step685 (by decide +kernel)

theorem fact0Step718 : fact0D [67, 100] :=
  checkedStep (x := 34) (A := [67, 68]) (B := [69, 100]) fact0Step682 fact0Step716 (by decide +kernel)

theorem fact0Step719 : fact0D [130] :=
  checkedStep (x := 34) (A := [130, 68]) (B := [69, 130]) fact0Step683 fact0Step717 (by decide +kernel)

theorem fact0Step720 : fact0D [128] :=
  checkedStep (x := 65) (A := [130]) (B := [128, 131]) fact0Step719 fact0Input146 (by decide +kernel)

theorem fact0Step721 : fact0D [127, 158] :=
  checkedStep (x := 64) (A := [128]) (B := [127, 129, 158]) fact0Step720 fact0Input161 (by decide +kernel)

theorem fact0Step722 : fact0D [67, 98] :=
  checkedStep (x := 50) (A := [67, 100]) (B := [67, 98, 101]) fact0Step718 fact0Input131 (by decide +kernel)

theorem fact0Step723 : fact0D [124, 127] :=
  checkedStep (x := 79) (A := [127, 158]) (B := [159, 124, 127]) fact0Step721 fact0Step127 (by decide +kernel)

theorem fact0Step724 : fact0D [67, 96] :=
  checkedStep (x := 49) (A := [67, 98]) (B := [96, 99]) fact0Step722 fact0Step688 (by decide +kernel)

theorem fact0Step725 : fact0D [96] :=
  checkedStep (x := 33) (A := [96, 66]) (B := [67, 96]) fact0Step691 fact0Step724 (by decide +kernel)

theorem fact0Step726 : fact0D [126] :=
  checkedStep (x := 48) (A := [96]) (B := [97, 126]) fact0Step725 fact0Step695 (by decide +kernel)

theorem fact0Step727 : fact0D [156] :=
  checkedStep (x := 48) (A := [96]) (B := [97, 156]) fact0Step725 fact0Step700 (by decide +kernel)

theorem fact0Step728 : fact0D [124] :=
  checkedStep (x := 63) (A := [126]) (B := [124, 127]) fact0Step726 fact0Step723 (by decide +kernel)

theorem fact0Step729 : fact0D [123, 154] :=
  checkedStep (x := 78) (A := [156]) (B := [123, 154, 157]) fact0Step727 fact0Input159 (by decide +kernel)

theorem fact0Step730 : fact0D [90] :=
  checkedStep (x := 62) (A := [124]) (B := [125, 90]) fact0Step728 fact0Step710 (by decide +kernel)

theorem fact0Step731 : fact0D [122] :=
  checkedStep (x := 62) (A := [124]) (B := [122, 125]) fact0Step728 fact0Step711 (by decide +kernel)

theorem fact0Step732 : fact0D [24] :=
  checkedStep (x := 62) (A := [124]) (B := [125, 24]) fact0Step728 fact0Step714 (by decide +kernel)

theorem fact0Step733 : fact0D [22] :=
  checkedStep (x := 62) (A := [124]) (B := [125, 22]) fact0Step728 fact0Step715 (by decide +kernel)

theorem fact0Step734 : fact0D [88, 121] :=
  checkedStep (x := 45) (A := [90]) (B := [88, 91, 121]) fact0Step730 fact0Input126 (by decide +kernel)

theorem fact0Step735 : fact0D [121, 56] :=
  checkedStep (x := 45) (A := [90]) (B := [121, 91, 56]) fact0Step730 fact0Step149 (by decide +kernel)

theorem fact0Step736 : fact0D [120, 153] :=
  checkedStep (x := 61) (A := [122]) (B := [120, 123, 153]) fact0Step731 fact0Input142 (by decide +kernel)

theorem fact0Step737 : fact0D [54, 57] :=
  checkedStep (x := 12) (A := [24]) (B := [25, 54, 57]) fact0Step732 fact0Step110 (by decide +kernel)

theorem fact0Step738 : fact0D [20, 53] :=
  checkedStep (x := 11) (A := [22]) (B := [20, 23, 53]) fact0Step733 fact0Input92 (by decide +kernel)

theorem fact0Step739 : fact0D [50, 53] :=
  checkedStep (x := 11) (A := [22]) (B := [23, 50, 53]) fact0Step733 fact0Step25 (by decide +kernel)

theorem fact0Step740 : fact0D [154] :=
  checkedStep (x := 61) (A := [122]) (B := [123, 154]) fact0Step731 fact0Step729 (by decide +kernel)

theorem fact0Step741 : fact0D [152] :=
  checkedStep (x := 77) (A := [154]) (B := [152, 155]) fact0Step740 fact0Input158 (by decide +kernel)

theorem fact0Step742 : fact0D [120] :=
  checkedStep (x := 76) (A := [152]) (B := [120, 153]) fact0Step741 fact0Step736 (by decide +kernel)

theorem fact0Step743 : fact0D [88] :=
  checkedStep (x := 60) (A := [120]) (B := [88, 121]) fact0Step742 fact0Step734 (by decide +kernel)

theorem fact0Step744 : fact0D [56] :=
  checkedStep (x := 60) (A := [120]) (B := [121, 56]) fact0Step742 fact0Step735 (by decide +kernel)

theorem fact0Step745 : fact0D [87, 118] :=
  checkedStep (x := 60) (A := [120]) (B := [87, 118, 121]) fact0Step742 fact0Input141 (by decide +kernel)

theorem fact0Step746 : fact0D [55, 86] :=
  checkedStep (x := 44) (A := [88]) (B := [55, 86, 89]) fact0Step743 fact0Input125 (by decide +kernel)

theorem fact0Step747 : fact0D [54] :=
  checkedStep (x := 28) (A := [56]) (B := [54, 57]) fact0Step744 fact0Step737 (by decide +kernel)

theorem fact0Step748 : fact0D [52, 85] :=
  checkedStep (x := 27) (A := [54]) (B := [52, 55, 85]) fact0Step747 fact0Input108 (by decide +kernel)

theorem fact0Step749 : fact0D [53, 18] :=
  checkedStep (x := 10) (A := [20, 53]) (B := [18, 21]) fact0Step738 fact0Input91 (by decide +kernel)

theorem fact0Step750 : fact0D [84, 87] :=
  checkedStep (x := 59) (A := [87, 118]) (B := [119, 84, 87]) fact0Step745 fact0Step647 (by decide +kernel)

theorem fact0Step751 : fact0D [86] :=
  checkedStep (x := 27) (A := [54]) (B := [55, 86]) fact0Step747 fact0Step746 (by decide +kernel)

theorem fact0Step752 : fact0D [118] :=
  checkedStep (x := 43) (A := [86]) (B := [87, 118]) fact0Step751 fact0Step745 (by decide +kernel)

theorem fact0Step753 : fact0D [116] :=
  checkedStep (x := 59) (A := [118]) (B := [116, 119]) fact0Step752 fact0Step657 (by decide +kernel)

theorem fact0Step754 : fact0D [83, 114] :=
  checkedStep (x := 58) (A := [116]) (B := [83, 114, 117]) fact0Step753 fact0Input139 (by decide +kernel)

theorem fact0Step755 : fact0D [84] :=
  checkedStep (x := 43) (A := [86]) (B := [84, 87]) fact0Step751 fact0Step750 (by decide +kernel)

theorem fact0Step756 : fact0D [52] :=
  checkedStep (x := 42) (A := [84]) (B := [52, 85]) fact0Step755 fact0Step748 (by decide +kernel)

theorem fact0Step757 : fact0D [51, 82] :=
  checkedStep (x := 42) (A := [84]) (B := [51, 82, 85]) fact0Step755 fact0Input123 (by decide +kernel)

theorem fact0Step758 : fact0D [50] :=
  checkedStep (x := 26) (A := [52]) (B := [50, 53]) fact0Step756 fact0Step739 (by decide +kernel)

theorem fact0Step759 : fact0D [18] :=
  checkedStep (x := 26) (A := [52]) (B := [53, 18]) fact0Step756 fact0Step749 (by decide +kernel)

theorem fact0Step760 : fact0D [48, 81] :=
  checkedStep (x := 25) (A := [50]) (B := [48, 51, 81]) fact0Step758 fact0Input106 (by decide +kernel)

theorem fact0Step761 : fact0D [16, 49] :=
  checkedStep (x := 9) (A := [18]) (B := [16, 19, 49]) fact0Step759 fact0Input90 (by decide +kernel)

theorem fact0Step762 : fact0D [80, 83] :=
  checkedStep (x := 57) (A := [83, 114]) (B := [115, 80, 83]) fact0Step754 fact0Step648 (by decide +kernel)

theorem fact0Step763 : fact0D [82] :=
  checkedStep (x := 25) (A := [50]) (B := [51, 82]) fact0Step758 fact0Step757 (by decide +kernel)

theorem fact0Step764 : fact0D [114] :=
  checkedStep (x := 41) (A := [82]) (B := [83, 114]) fact0Step763 fact0Step754 (by decide +kernel)

theorem fact0Step765 : fact0D [112] :=
  checkedStep (x := 57) (A := [114]) (B := [112, 115]) fact0Step764 fact0Step661 (by decide +kernel)

theorem fact0Step766 : fact0D [79, 110] :=
  checkedStep (x := 56) (A := [112]) (B := [79, 110, 113]) fact0Step765 fact0Input137 (by decide +kernel)

theorem fact0Step767 : fact0D [46, 49] :=
  checkedStep (x := 8) (A := [16, 49]) (B := [17, 46, 49]) fact0Step761 fact0Step108 (by decide +kernel)

theorem fact0Step768 : fact0D [80] :=
  checkedStep (x := 41) (A := [82]) (B := [80, 83]) fact0Step763 fact0Step762 (by decide +kernel)

theorem fact0Step769 : fact0D [48] :=
  checkedStep (x := 40) (A := [80]) (B := [48, 81]) fact0Step768 fact0Step760 (by decide +kernel)

theorem fact0Step770 : fact0D [47, 78] :=
  checkedStep (x := 40) (A := [80]) (B := [47, 78, 81]) fact0Step768 fact0Input121 (by decide +kernel)

theorem fact0Step771 : fact0D [16] :=
  checkedStep (x := 24) (A := [48]) (B := [16, 49]) fact0Step769 fact0Step761 (by decide +kernel)

theorem fact0Step772 : fact0D [14] :=
  checkedStep (x := 8) (A := [16]) (B := [14, 17]) fact0Step771 fact0Input89 (by decide +kernel)

theorem fact0Step773 : fact0D [12, 45] :=
  checkedStep (x := 7) (A := [14]) (B := [12, 15, 45]) fact0Step772 fact0Input88 (by decide +kernel)

theorem fact0Step774 : fact0D [76, 79] :=
  checkedStep (x := 55) (A := [79, 110]) (B := [111, 76, 79]) fact0Step766 fact0Step672 (by decide +kernel)

theorem fact0Step775 : fact0D [46] :=
  checkedStep (x := 24) (A := [48]) (B := [46, 49]) fact0Step769 fact0Step767 (by decide +kernel)

theorem fact0Step776 : fact0D [44, 77] :=
  checkedStep (x := 23) (A := [46]) (B := [44, 47, 77]) fact0Step775 fact0Input104 (by decide +kernel)

theorem fact0Step777 : fact0D [78] :=
  checkedStep (x := 23) (A := [46]) (B := [47, 78]) fact0Step775 fact0Step770 (by decide +kernel)

theorem fact0Step778 : fact0D [110] :=
  checkedStep (x := 39) (A := [78]) (B := [79, 110]) fact0Step777 fact0Step766 (by decide +kernel)

theorem fact0Step779 : fact0D [108] :=
  checkedStep (x := 55) (A := [110]) (B := [108, 111]) fact0Step778 fact0Step671 (by decide +kernel)

theorem fact0Step780 : fact0D [75, 106] :=
  checkedStep (x := 54) (A := [108]) (B := [75, 106, 109]) fact0Step779 fact0Input135 (by decide +kernel)

theorem fact0Step781 : fact0D [42, 45] :=
  checkedStep (x := 6) (A := [12, 45]) (B := [13, 42, 45]) fact0Step773 fact0Step107 (by decide +kernel)

theorem fact0Step782 : fact0D [76] :=
  checkedStep (x := 39) (A := [78]) (B := [76, 79]) fact0Step777 fact0Step774 (by decide +kernel)

theorem fact0Step783 : fact0D [43, 74] :=
  checkedStep (x := 38) (A := [76]) (B := [43, 74, 77]) fact0Step782 fact0Input119 (by decide +kernel)

theorem fact0Step784 : fact0D [44] :=
  checkedStep (x := 38) (A := [76]) (B := [44, 77]) fact0Step782 fact0Step776 (by decide +kernel)

theorem fact0Step785 : fact0D [12] :=
  checkedStep (x := 22) (A := [44]) (B := [12, 45]) fact0Step784 fact0Step773 (by decide +kernel)

theorem fact0Step786 : fact0D [10] :=
  checkedStep (x := 6) (A := [12]) (B := [10, 13]) fact0Step785 fact0Input87 (by decide +kernel)

theorem fact0Step787 : fact0D [8, 41] :=
  checkedStep (x := 5) (A := [10]) (B := [8, 11, 41]) fact0Step786 fact0Input86 (by decide +kernel)

theorem fact0Step788 : fact0D [72, 75] :=
  checkedStep (x := 53) (A := [75, 106]) (B := [107, 72, 75]) fact0Step780 fact0Step674 (by decide +kernel)

theorem fact0Step789 : fact0D [42] :=
  checkedStep (x := 22) (A := [44]) (B := [42, 45]) fact0Step784 fact0Step781 (by decide +kernel)

theorem fact0Step790 : fact0D [40, 73] :=
  checkedStep (x := 21) (A := [42]) (B := [40, 43, 73]) fact0Step789 fact0Input102 (by decide +kernel)

theorem fact0Step791 : fact0D [74] :=
  checkedStep (x := 21) (A := [42]) (B := [43, 74]) fact0Step789 fact0Step783 (by decide +kernel)

theorem fact0Step792 : fact0D [106] :=
  checkedStep (x := 37) (A := [74]) (B := [75, 106]) fact0Step791 fact0Step780 (by decide +kernel)

theorem fact0Step793 : fact0D [104] :=
  checkedStep (x := 53) (A := [106]) (B := [104, 107]) fact0Step792 fact0Step673 (by decide +kernel)

theorem fact0Step794 : fact0D [71, 102] :=
  checkedStep (x := 52) (A := [104]) (B := [71, 102, 105]) fact0Step793 fact0Input133 (by decide +kernel)

theorem fact0Step795 : fact0D [38, 41] :=
  checkedStep (x := 4) (A := [8, 41]) (B := [9, 38, 41]) fact0Step787 fact0Step106 (by decide +kernel)

theorem fact0Step796 : fact0D [72] :=
  checkedStep (x := 37) (A := [74]) (B := [72, 75]) fact0Step791 fact0Step788 (by decide +kernel)

theorem fact0Step797 : fact0D [39, 70] :=
  checkedStep (x := 36) (A := [72]) (B := [39, 70, 73]) fact0Step796 fact0Input117 (by decide +kernel)

theorem fact0Step798 : fact0D [40] :=
  checkedStep (x := 36) (A := [72]) (B := [40, 73]) fact0Step796 fact0Step790 (by decide +kernel)

theorem fact0Step799 : fact0D [8] :=
  checkedStep (x := 20) (A := [40]) (B := [8, 41]) fact0Step798 fact0Step787 (by decide +kernel)

theorem fact0Step800 : fact0D [6] :=
  checkedStep (x := 4) (A := [8]) (B := [6, 9]) fact0Step799 fact0Input85 (by decide +kernel)

theorem fact0Step801 : fact0D [39, 69] :=
  checkedStep (x := 3) (A := [6]) (B := [39, 69, 7]) fact0Step800 fact0Step105 (by decide +kernel)

theorem fact0Step802 : fact0D [68, 71] :=
  checkedStep (x := 51) (A := [71, 102]) (B := [103, 68, 71]) fact0Step794 fact0Step678 (by decide +kernel)

theorem fact0Step803 : fact0D [38] :=
  checkedStep (x := 20) (A := [40]) (B := [38, 41]) fact0Step798 fact0Step795 (by decide +kernel)

theorem fact0Step804 : fact0D [70] :=
  checkedStep (x := 19) (A := [38]) (B := [39, 70]) fact0Step803 fact0Step797 (by decide +kernel)

theorem fact0Step805 : fact0D [69] :=
  checkedStep (x := 19) (A := [38]) (B := [39, 69]) fact0Step803 fact0Step801 (by decide +kernel)

theorem fact0Step806 : fact0D [71] :=
  checkedStep (x := 34) (A := [68, 71]) (B := [69]) fact0Step802 fact0Step805 (by decide +kernel)

theorem fact0Step807 : fact0D [] :=
  checkedStep (x := 35) (A := [70]) (B := [71]) fact0Step804 fact0Step806 (by decide +kernel)

set_option maxRecDepth 12000 in
theorem fact0 : derive (formula (ring 5 16) 0 1) 4 ∅ := by
  rw [← fact0Same]
  exact fact0Step807
end PEqualNP.Outside.L_lib_28394_aux

theorem PEqualNP.Outside.L_lib_28394 :
    ¬ (let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
              ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
                (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
                  (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
                    (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
                  (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
                  R (C1.erase (x, true) ∪ C2.erase (x, false))) →
                R C
    let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
              ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
              (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
              (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
    let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
              (List.range (k * m)).map (fun v =>
                ((v / m) * m + (v % m + 1) % m) ::
                  ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
                   (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
    ¬ Der (Cls (Ring 5 16) 0 1) 4 ∅) := by
  exact (fun h1 => h1 PEqualNP.Outside.L_lib_28394_aux.fact0)

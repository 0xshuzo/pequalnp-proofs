import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27709_aux


abbrev Cnf := List (List ℕ)

def litval (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) != (l % 2 == 1)

def negLit (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

theorem negates (a : ℕ → Bool) (l : ℕ) : litval a (negLit l) = !(litval a l) := by
  unfold negLit litval
  have hp := Nat.mod_lt l (by decide : 0 < 2)
  by_cases h : l % 2 = 0
  · have hd : (l+1)/2 = l/2 := by omega
    have hm : (l+1)%2 = 1 := by omega
    rw [ite_eq_left h, hd, hm, h]
    cases a (l/2) <;> rfl
  · have hd : (l-1)/2 = l/2 := by omega
    have hm : (l-1)%2 = 0 := by omega
    have hm' : l%2 = 1 := by omega
    rw [ite_eq_right h, hd, hm, hm']
    cases a (l/2) <;> rfl

def Sat (a : ℕ → Bool) (C : List ℕ) : Prop := ∃ p∈C, litval a p = true

def falseKnown (a : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ p : ℕ, m.testBit p = true → litval a p = false

def mark (m p : ℕ) : ℕ := m ||| (1 <<< p)

theorem mark_spec (m p q : ℕ) : (mark m p).testBit q = true ↔ m.testBit q = true ∨ q = p := by
  have hs : (1 : ℕ) <<< p = 2 ^ p := by simp [Nat.shiftLeft_eq]
  simp only [mark, hs, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · exact Or.inr h.symm
  · exact Or.inl h
  · exact Or.inr h.symm

theorem mark_known {a : ℕ → Bool} {m p : ℕ} (hm : falseKnown a m)
    (hp : litval a p = false) : falseKnown a (mark m p) := by
  intro q hq
  rcases (mark_spec m p q).mp hq with hh | rfl
  · exact hm q hh
  · exact hp

theorem start_false {a : ℕ → Bool} (C : List ℕ) (h : ¬ Sat a C) :
    falseKnown a (C.foldl mark 0) := by
  have start : falseKnown a 0 := by simp [falseKnown]
  suffices H : ∀ (L : List ℕ) (m : ℕ), falseKnown a m →
      (∀ p∈L, litval a p = false) → falseKnown a (L.foldl mark m) by
    apply H C 0 start
    intro p hp
    exact Bool.eq_false_of_not_eq_true (fun htrue => h ⟨p,hp,htrue⟩)
  intro L
  induction L with
  | nil => simp
  | cons p L ih =>
    intro m hm hL
    apply ih (mark m p) (mark_known hm (hL p (by simp)))
    exact fun u hu => hL u (List.mem_cons_of_mem _ hu)

def clause (F : Array (List ℕ)) (i : ℕ) : List ℕ := F[i]?.getD []

def steps (F : Array (List ℕ)) (cut : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | [(i,_)], m => decide (i < cut) && (clause F i).all (m.testBit)
  | (i,p) :: t, m =>
    decide (i < cut) && (clause F i).all (fun l => (l == p) || m.testBit l) &&
      steps F cut t (mark m (negLit p))

theorem steps_sound (F : Array (List ℕ)) (cut : ℕ) (a : ℕ → Bool)
    (hF : ∀ i < cut, Sat a (clause F i)) (hints : List (ℕ × ℕ)) (m : ℕ)
    (hm : falseKnown a m) (h : steps F cut hints m = true) : False := by
  induction hints generalizing m with
  | nil => simp [steps] at h
  | cons e rest ih =>
    rcases e with ⟨i,p⟩
    cases rest with
    | nil =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1
      have hf := hm _ (List.all_eq_true.mp h.2 l hl)
      exact Bool.false_ne_true (hf.symm.trans ht)
    | cons e t =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1.1
      have ch := List.all_eq_true.mp h.1.2 l hl
      simp only [Bool.or_eq_true, beq_iff_eq] at ch
      rcases ch with rfl | hf
      · have hn : litval a (negLit l) = false := by rw [negates, ht]; rfl
        exact ih _ (mark_known hm hn) h.2
      · exact Bool.false_ne_true ((hm _ hf).symm.trans ht)

theorem rup (F : Array (List ℕ)) (a : ℕ → Bool) (cut : ℕ) (hints : List (ℕ × ℕ))
    (hF : ∀ i < cut, Sat a (clause F i)) (h : steps F cut hints ((clause F cut).foldl mark 0) = true) :
    Sat a (clause F cut) := by
  classical
  by_contra hn
  exact steps_sound F cut a hF hints _ (start_false _ hn) h

def colorVar (v c : ℕ) : ℕ := 3*v+c

def encode (n : ℕ) (edges : List (ℕ × ℕ)) : Cnf :=
  ((List.range n).map fun v => [2*colorVar v 0,2*colorVar v 1,2*colorVar v 2]) ++
    (edges.flatMap fun e => (List.range 3).map (fun c => [2*colorVar e.1 c+1,2*colorVar e.2 c+1]))

def project (c : ℕ → Fin 3) (x : ℕ) : Bool := c (x / 3) == Fin.ofNat 3 x

theorem vertex_value (col : ℕ → Fin 3) (v c : ℕ) (hc : c < 3) :
    project col (colorVar v c) = (col v == ⟨c,hc⟩) := by
  have hdiv : (3*v+c)/3=v := by omega
  have hmod : (3*v+c)%3=c := by omega
  have he : Fin.ofNat 3 (3*v+c) = ⟨c,hc⟩ := Fin.ext hmod
  unfold project colorVar
  rw [hdiv,he]

theorem pos_value (A : ℕ → Bool) (v : ℕ) : litval A (2*v) = A v := by
  have he : 2*v/2 = v := by omega
  have hm : 2*v%2 = 0 := by omega
  simp [litval,he,hm]

theorem neg_value (A : ℕ → Bool) (v : ℕ) : litval A (2*v+1) = !A v := by
  have he : (2*v+1)/2 = v := by omega
  have hm : (2*v+1)%2 = 1 := by omega
  simp [litval,he,hm]

theorem encoding_sat (n : ℕ) (E : List (ℕ × ℕ)) (co : ℕ → Fin 3)
    (h : ∀ e∈E, co e.1 ≠ co e.2) : ∀ C∈encode n E, Sat (project co) C := by
  intro C hC
  simp only [encode, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hC
  rcases hC with ⟨v,hv,rfl⟩ | ⟨e,he,c,hc,rfl⟩
  · let x := co v
    refine ⟨2*colorVar v x.val, ?_, ?_⟩
    · have hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by have h := x.isLt; omega
      rcases hx with he | he | he <;> simp [he]
    · rw [pos_value, vertex_value _ _ _ x.isLt]
      exact beq_iff_eq.mpr rfl
  · by_cases h' : co e.1 = (⟨c,hc⟩ : Fin 3)
    · have hn : co e.2 ≠ (⟨c,hc⟩ : Fin 3) := fun e' => h e he (h'.trans e'.symm)
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
      rw [neg_value, vertex_value _ _ _ hc, beq_eq_false_iff_ne.mpr hn]
      rfl
    · refine ⟨_, List.mem_cons_self .., ?_⟩
      rw [neg_value, vertex_value _ _ _ hc, beq_eq_false_iff_ne.mpr h']
      rfl

def fixedEncoding (n : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) : Cnf :=
  encode n E ++ [[2*colorVar u 0], [2*colorVar v 1]]

theorem normalize (co : ℕ → Fin 3) (u v : ℕ) (diff : co u ≠ co v) :
    ∃ b : ℕ → Fin 3, b u = 0 ∧ b v = 1 ∧ ∀ a c, co a ≠ co c → b a ≠ b c := by
  let s := Equiv.swap (co u) (0 : Fin 3)
  let t := Equiv.swap (s (co v)) (1 : Fin 3)
  have hu : s (co u) = 0 := Equiv.swap_apply_left _ _
  have hv : s (co v) ≠ 0 := fun h => diff (s.injective (hu.trans h.symm))
  have h0 : t 0 = 0 := Equiv.swap_apply_of_ne_of_ne (fun h => hv h.symm) (by decide)
  have h1 : t (s (co v)) = 1 := Equiv.swap_apply_left _ _
  exact ⟨fun i => t (s (co i)), hu.symm ▸ h0, h1, fun a c h e => h (s.injective (t.injective e))⟩

theorem fixed_sat (n : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) (huv : (u,v) ∈ E)
    (co : ℕ → Fin 3) (h : ∀ e ∈ E, co e.1 ≠ co e.2) :
    ∃ a : ℕ → Bool, ∀ C ∈ fixedEncoding n E u v, Sat a C := by
  obtain ⟨b,hu,hv,hb⟩ := normalize co u v (h (u,v) huv)
  refine ⟨project b, ?_⟩
  intro C hc
  rcases List.mem_append.mp hc with hc | hc
  · exact encoding_sat n E b (fun e he => hb _ _ (h e he)) C hc
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨2*colorVar u 0, by simp, ?_⟩
      rw [pos_value, vertex_value _ _ _ (by decide), hu]
      rfl
    · refine ⟨2*colorVar v 1, by simp, ?_⟩
      rw [pos_value, vertex_value _ _ _ (by decide), hv]
      rfl

def arr (initial : Cnf) (extra : Array (List ℕ)) : Array (List ℕ) := initial.toArray ++ extra

def dataAt (H : Array (List (ℕ × ℕ))) (i : ℕ) := H[i]?.getD []

def verify (initial : Cnf) (extra : Array (List ℕ)) (H : Array (List (ℕ × ℕ))) (i : ℕ) : Bool :=
  let F := arr initial extra
  let j := initial.length + i
  steps F j (dataAt H i) ((clause F j).foldl mark 0)

theorem proof_unsat (initial : Cnf) (extra : Array (List ℕ))
    (H : Array (List (ℕ × ℕ))) (k : ℕ) (hk : k < extra.size)
    (empty : clause (arr initial extra) (initial.length+k) = [])
    (checked : ∀ i < extra.size, verify initial extra H i = true)
    (A : ℕ → Bool) (hinit : ∀ C ∈ initial, Sat A C) : False := by
  have all (i : ℕ) (hi : i < initial.length + extra.size) : Sat A (clause (arr initial extra) i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases he : i < initial.length
      · apply hinit
        have hv : i < initial.toArray.size := by simpa using he
        have hb : i < (arr initial extra).size := by simp [arr]; omega
        have e : clause (arr initial extra) i = initial[i] := by
          unfold clause
          rw [Array.getElem?_eq_getElem hb]
          simp [arr, Array.getElem_append_left hv]
        rw [e]
        exact List.getElem_mem he
      · have hj : i-initial.length < extra.size := by omega
        have e : initial.length + (i-initial.length) = i := by omega
        have h := checked (i-initial.length) hj
        unfold verify at h
        rw [e] at h
        exact rup _ A i _ (fun j hj => ih j hj (hj.trans hi)) h
  have h := all (initial.length+k) (by omega)
  rw [empty] at h
  simp [Sat] at h


def edges : List (ℕ × ℕ) := [(0, 1), (0, 5), (0, 8), (0, 12), (1, 2), (1, 6), (1, 9), (2, 3), (2, 7), (2, 10), (3, 4), (3, 8), (3, 11), (4, 5), (4, 9), (4, 12), (5, 6), (5, 10), (6, 7), (6, 11), (7, 8), (7, 12), (8, 9), (9, 10), (10, 11), (11, 12)]

def initial : Cnf := fixedEncoding 13 edges 0 8

set_option maxRecDepth 10000 in
def additionalSegment0 : Array (List ℕ) := #[
  [7],
  [31],
  [73],
  [21],
  [45],
  [57],
  [67, 43],
  [77],
  [74],
  [27],
  [69],
  [67],
  [70],
  [23],
  [65],
  [18],
  [25],
  [28],
  [35],
  [59],
  [32],
  [54],
  [63],
  [61]
]

set_option maxRecDepth 10000 in
def additionalSegment1 : Array (List ℕ) := #[
  []
]

def additional : Array (List ℕ) := additionalSegment0 ++ additionalSegment1

set_option maxRecDepth 10000 in
def hintsSegment0 : Array (List (ℕ × ℕ)) := #[
  [(13, 1), (91, 0)],
  [(16, 1), (91, 0)],
  [(22, 1), (91, 0)],
  [(47, 51), (92, 0)],
  [(74, 51), (92, 0)],
  [(80, 51), (92, 0)],
  [(37, 13), (49, 19), (67, 37), (85, 61), (93, 7), (94, 31), (96, 21), (3, 22), (36, 17), (2, 14), (26, 9), (41, 63), (1, 10), (10, 64), (30, 41), (66, 35), (5, 32), (6, 38), (62, 0)],
  [(60, 29), (78, 47), (90, 71), (93, 7), (94, 31), (96, 21), (97, 45), (7, 42), (37, 13), (67, 37), (99, 67), (11, 68), (71, 39), (6, 40), (30, 11), (63, 35), (1, 8), (5, 32), (26, 15), (53, 27), (2, 16), (4, 24), (36, 23), (43, 19), (3, 0)],
  [(95, 73), (100, 77), (12, 0)],
  [(59, 75), (101, 0)],
  [(89, 75), (101, 0)],
  [(49, 19), (70, 37), (93, 7), (96, 21), (97, 45), (98, 57), (99, 43), (102, 27), (3, 22), (7, 46), (45, 29), (69, 41), (4, 24), (6, 38), (29, 9), (55, 55), (1, 10), (9, 58), (33, 0)],
  [(103, 69), (104, 67), (11, 0)],
  [(51, 71), (105, 0)],
  [(87, 71), (105, 0)],
  [(96, 21), (106, 23), (3, 0)],
  [(43, 19), (108, 0)],
  [(102, 27), (109, 25), (4, 0)],
  [(54, 29), (110, 0)],
  [(57, 29), (110, 0)],
  [(94, 31), (111, 35), (5, 0)],
  [(98, 57), (112, 59), (9, 0)],
  [(65, 33), (113, 0)],
  [(82, 55), (114, 0)]
]

set_option maxRecDepth 10000 in
def hintsSegment1 : Array (List (ℕ × ℕ)) := #[
  [(107, 65), (115, 63), (116, 61), (10, 0)]
]

def hints : Array (List (ℕ × ℕ)) := hintsSegment0 ++ hintsSegment1

def validBlock (block : ℕ) : Bool :=
  (List.range' (32 * block) 32).all fun i =>
    if i < additional.size then verify initial additional hints i else true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem allChunks (i : Fin 1) : validBlock i.val = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 30000 in
theorem every (i : ℕ) (hi : i < additional.size) : verify initial additional hints i = true := by
  have hb : additional.size = 25 := by rfl
  let v : Fin 1 := ⟨i / 32, by omega⟩
  have hv := List.all_eq_true.mp (allChunks v) i (by
    simp only [List.mem_range']
    refine ⟨i % 32, Nat.mod_lt _ (by decide), ?_⟩
    change i = 32 * (i / 32) + 1 * (i % 32)
    omega)
  simpa only [ite_eq_left hi] using hv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem no_coloring : ¬ ∃ co : ℕ → Fin 3, ∀ e∈edges, co e.1 ≠ co e.2 := by
  rintro ⟨A,hA⟩
  obtain ⟨B,hB⟩ := fixed_sat 13 edges 0 8 (by decide) A hA
  exact proof_unsat initial additional hints 24 (by decide) (by rfl) every
    B hB

end PEqualNP.Outside.L_lib_27709_aux

theorem PEqualNP.Outside.L_lib_27709 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 5), (0, 8), (0, 12), (1, 2), (1, 6), (1, 9), (2, 3), (2, 7), (2, 10), (3, 4), (3, 8), (3, 11), (4, 5), (4, 9), (4, 12), (5, 6), (5, 10), (6, 7), (6, 11), (7, 8), (7, 12), (8, 9), (9, 10), (10, 11), (11, 12)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E h
  subst E
  exact PEqualNP.Outside.L_lib_27709_aux.no_coloring

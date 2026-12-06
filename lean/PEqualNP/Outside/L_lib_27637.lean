import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27637

abbrev Edge := ℕ × ℕ
abbrev Face := ℕ × ℕ × ℕ × ℕ

def rim : Face → List Edge
  | (a,b,c,d) => [(a,b),(b,c),(c,d),(d,a)]

def key (e : Edge) : Edge :=
  if e.1 ≤ e.2 then e else e.swap

def down (e : Edge) : ℕ := if e.1 ≤ e.2 then 0 else 1

def turn (a b : Fin 3) : ℕ := if (a.val + 1) % 3 = b.val then 1 else 0

def count (w : Edge → ℕ) (es : List Edge) := (es.map w).sum

def weight (col : ℕ → Fin 3) (e : Edge) := turn (col e.1) (col e.2)

lemma reversal : ∀ a b : Fin 3, a ≠ b → turn a b + turn b a = 1 := by decide +kernel

lemma square : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
    (turn a b + turn b c + turn c d + turn d a) % 2 = 0 := by decide +kernel

lemma parity (col : ℕ → Fin 3) (e : Edge) (h : col e.1 ≠ col e.2) :
    (weight col (key e) + down e) % 2 = weight col e % 2 := by
  rcases e with ⟨a,b⟩
  by_cases hab : a ≤ b
  · simp [key, down, hab]
  · have := reversal _ _ h
    simp [key, down, weight, hab] at *
    omega

lemma faceParity (col : ℕ → Fin 3) (f : Face)
    (h : ∀ e ∈ rim f, col e.1 ≠ col e.2) :
    (count (weight col) ((rim f).map key) + count down (rim f)) % 2 = 0 := by
  rcases f with ⟨a,b,c,d⟩
  have hab := h (a,b) (by simp [rim])
  have hbc := h (b,c) (by simp [rim])
  have hcd := h (c,d) (by simp [rim])
  have hda := h (d,a) (by simp [rim])
  have hh := square _ _ _ _ hab hbc hcd hda
  have h₁ := parity col (a,b) hab
  have h₂ := parity col (b,c) hbc
  have h₃ := parity col (c,d) hcd
  have h₄ := parity col (d,a) hda
  change (weight col (a,b) + weight col (b,c) + weight col (c,d) + weight col (d,a)) % 2 = 0 at hh
  simp only [count, rim, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

lemma allParity (col : ℕ → Fin 3) (fs : List Face)
    (h : ∀ e ∈ fs.flatMap rim, col e.1 ≠ col e.2) :
    (count (weight col) ((fs.flatMap rim).map key) + count down (fs.flatMap rim)) % 2 = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.flatMap_cons, List.mem_append, or_imp, forall_and] at h
    have hf := faceParity col f h.1
    have ht := ih h.2
    simp only [List.flatMap_cons, List.map_append, count, List.sum_append] at *
    omega

lemma obstruction (fs : List Face) (col : ℕ → Fin 3)
    (hp : ∀ e ∈ fs.flatMap rim, col e.1 ≠ col e.2)
    (hd : count down (fs.flatMap rim) % 2 = 1)
    (hm : let ks := (fs.flatMap rim).map key; ks.Perm (ks.eraseDups ++ ks.eraseDups)) : False := by
  have hs := (hm.map (weight col)).sum_eq
  simp only [List.map_append, List.sum_append] at hs
  have ht := allParity col fs hp
  unfold count at hd ht
  omega

def leftFaces : List Face :=
  [(2,10,14,23),(2,10,22,39),(2,23,18,39),(3,6,19,31),(3,6,33,53),
   (3,22,10,53),(3,22,39,31),(4,9,8,14),(4,9,16,24),(4,14,23,25),
   (4,24,37,25),(6,19,35,50),(6,33,16,50),(8,9,51,11),(8,11,33,53),
   (8,14,10,53),(9,16,50,51),(11,24,16,33),(11,24,37,51),(13,18,23,25),
   (13,18,39,40),(13,25,37,35),(13,35,19,40),(19,31,39,40),(35,37,51,50)]

def rightFaces : List Face :=
  [(0,30,36,49),(0,30,46,38),(0,38,1,49),(1,26,7,42),(1,26,44,49),
   (1,38,27,42),(5,15,17,41),(5,15,21,28),(5,28,7,42),(5,41,27,42),
   (7,26,34,39),(7,28,52,39),(12,21,20,30),(12,21,28,52),(12,30,32,52),
   (15,17,44,48),(15,21,20,48),(17,34,26,44),(17,34,47,41),(20,30,36,48),
   (27,29,46,38),(27,29,47,41),(29,45,30,46),(29,45,43,47),(30,32,43,45),
   (32,43,39,52),(34,39,43,47),(36,48,44,49)]

lemma extendProper (col : ℕ → Fin 3) (E : List Edge) (extra : Edge) (fs : List Face)
    (h : ∀ e ∈ E, col e.1 ≠ col e.2) (hx : col extra.1 ≠ col extra.2)
    (hc : ∀ e ∈ fs.flatMap rim, key e ∈ extra :: E) :
    ∀ e ∈ fs.flatMap rim, col e.1 ≠ col e.2 := by
  intro e he
  have hk : col (key e).1 ≠ col (key e).2 := by
    rcases List.mem_cons.mp (hc e he) with eq | mem
    · simpa only [eq] using hx
    · exact h _ mem
  unfold key at hk
  split at hk
  · exact hk
  · exact Ne.symm hk

end PEqualNP.Outside.L_lib_27637

open PEqualNP.Outside.L_lib_27637

set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_lib_27637 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 30), (0, 38), (0, 49), (1, 26), (1, 38), (1, 42), (1, 49), (2, 10), (2, 23), (2, 39), (3, 6), (3, 22), (3, 31), (3, 53), (4, 9), (4, 14), (4, 24), (4, 25), (5, 15), (5, 28), (5, 41), (5, 42), (6, 19), (6, 33), (6, 50), (7, 26), (7, 28), (7, 39), (7, 42), (8, 9), (8, 11), (8, 14), (8, 53), (9, 16), (9, 51), (10, 14), (10, 22), (10, 53), (11, 24), (11, 33), (11, 51), (12, 21), (12, 30), (12, 52), (13, 18), (13, 25), (13, 35), (13, 40), (14, 23), (15, 17), (15, 21), (15, 48), (16, 24), (16, 33), (16, 50), (17, 34), (17, 41), (17, 44), (18, 23), (18, 52), (19, 31), (19, 35), (19, 40), (20, 21), (20, 30), (20, 48), (21, 28), (22, 39), (23, 25), (24, 37), (25, 37), (26, 34), (26, 44), (27, 29), (27, 38), (27, 41), (27, 42), (28, 52), (29, 45), (29, 46), (29, 47), (30, 32), (30, 36), (30, 45), (30, 46), (31, 39), (32, 43), (32, 52), (33, 53), (34, 39), (34, 47), (35, 37), (35, 50), (36, 48), (36, 49), (37, 51), (38, 46), (39, 40), (39, 43), (41, 47), (43, 45), (43, 47), (44, 48), (44, 49), (50, 51)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE ⟨col, h⟩
  have hbridge := h (18,52) (by subst E; decide +kernel)
  by_cases hl : col 18 = col 39
  · have hr : col 39 ≠ col 52 := hl ▸ hbridge
    apply obstruction rightFaces col (extendProper col E (39,52) rightFaces h hr ?_) <;>
      subst E <;> decide +kernel
  · apply obstruction leftFaces col (extendProper col E (18,39) leftFaces h hl ?_) <;>
      subst E <;> decide +kernel

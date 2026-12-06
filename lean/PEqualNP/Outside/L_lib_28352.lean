import Mathlib.Data.List.Basic

namespace PEqualNP.Outside.L_lib_28352_aux

theorem false_of_not_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim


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
    exact false_of_not_true (fun htrue => h ⟨p,hp,htrue⟩)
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
    induction i using Nat.strongRecOn with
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
        exact rup _ A i _ (fun j hj => ih j hj (Nat.lt_trans hj hi)) h
  have h := all (initial.length+k) (by omega)
  rw [empty] at h
  simp [Sat] at h



def Arc (N : List (List ℕ)) (x y : ℕ) : Prop := y ∈ N.getD x []

def WalkPair (N : List (List ℕ)) (u v : ℕ) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = u ∧ q 0 = v ∧
    (∀ i, Arc N (p i) (p (i+1)) ∧ Arc N (q i) (q (i+1))) ∧
    ∀ i j, p i ≠ q j

def leftLit (x : ℕ) := 4*x
def rightLit (x : ℕ) := 4*x+2

def forwardClause (N : List (List ℕ)) (f : ℕ → ℕ) (x : ℕ) : List ℕ :=
  (f x+1) :: (N.getD x []).map f

def walkEncoding (N : List (List ℕ)) (u v : ℕ) : Cnf :=
  [[leftLit u],[rightLit v]] ++
    ((List.range N.length).flatMap fun x =>
      [[leftLit x+1,rightLit x+1],forwardClause N leftLit x,forwardClause N rightLit x])

theorem positive_lit (A : ℕ → Bool) (i : ℕ) : litval A (2*i) = A i := by
  have hd : (2*i)/2=i := by omega
  have hm : (2*i)%2=0 := by omega
  simp [litval,hd,hm]

theorem negative_lit (A : ℕ → Bool) (i : ℕ) : litval A (2*i+1) = !A i := by
  have hd : (2*i+1)/2=i := by omega
  have hm : (2*i+1)%2=1 := by omega
  simp [litval,hd,hm]

noncomputable def occupation (p q : ℕ → ℕ) (i : ℕ) : Bool :=
  if i % 2 = 0 then @decide (∃ t, p t=i/2) (Classical.propDecidable _)
  else @decide (∃ t, q t=i/2) (Classical.propDecidable _)

theorem occupied_left (p q : ℕ → ℕ) (x : ℕ) :
    litval (occupation p q) (leftLit x)=true ↔ ∃ t, p t=x := by
  unfold leftLit
  rw [show 4*x=2*(2*x) by omega,positive_lit,occupation,
    show (2*x)%2=0 by omega,show (2*x)/2=x by omega]
  simp only [ite_true]
  exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
    fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩

theorem occupied_right (p q : ℕ → ℕ) (x : ℕ) :
    litval (occupation p q) (rightLit x)=true ↔ ∃ t, q t=x := by
  unfold rightLit
  rw [show 4*x+2=2*(2*x+1) by omega,positive_lit,occupation,
    show (2*x+1)%2=1 by omega,show (2*x+1)/2=x by omega]
  rw [if_neg (by decide : (1:ℕ) ≠ 0)]
  exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
    fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩

theorem not_left (p q : ℕ → ℕ) (x : ℕ) :
    litval (occupation p q) (leftLit x+1) = !litval (occupation p q) (leftLit x) := by
  unfold leftLit
  rw [show 4*x=2*(2*x) by omega,negative_lit,positive_lit]

theorem not_right (p q : ℕ → ℕ) (x : ℕ) :
    litval (occupation p q) (rightLit x+1) = !litval (occupation p q) (rightLit x) := by
  unfold rightLit
  rw [show 4*x+2=2*(2*x+1) by omega,negative_lit,positive_lit]

theorem forward_sat {N : List (List ℕ)} {A : ℕ → Bool} {f w : ℕ → ℕ}
    (hs : ∀ i, Arc N (w i) (w (i+1)))
    (pos : ∀ x, litval A (f x)=true ↔ ∃ t, w t=x)
    (neg : ∀ x, litval A (f x+1) = !litval A (f x)) (x : ℕ) :
    Sat A (forwardClause N f x) := by
  by_cases ht : ∃ t, w t=x
  · obtain ⟨t,rfl⟩ := ht
    exact ⟨f (w (t+1)),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hs t,rfl⟩),
      (pos _).mpr ⟨t+1,rfl⟩⟩
  · refine ⟨f x+1,by simp [forwardClause],?_⟩
    have hn := false_of_not_true (fun h => ht ((pos x).mp h))
    rw [neg,hn]
    rfl

theorem pair_encoding {N : List (List ℕ)} {u v : ℕ} (h : WalkPair N u v) :
    ∃ A : ℕ → Bool, ∀ c ∈ walkEncoding N u v, Sat A c := by
  obtain ⟨p,q,hu,hv,steps,disjoint⟩ := h
  refine ⟨occupation p q,?_⟩
  intro c hc
  simp only [walkEncoding,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at hc
  rcases hc with (rfl|rfl)|⟨x,_,hc⟩
  · exact ⟨leftLit u,by simp,(occupied_left p q u).mpr ⟨0,hu⟩⟩
  · exact ⟨rightLit v,by simp,(occupied_right p q v).mpr ⟨0,hv⟩⟩
  · rcases hc with rfl|rfl|rfl
    · by_cases hp : litval (occupation p q) (leftLit x)=true
      · have hq : litval (occupation p q) (rightLit x)=false := by
          apply false_of_not_true
          intro hq
          obtain ⟨i,hi⟩ := (occupied_left p q x).mp hp
          obtain ⟨j,hj⟩ := (occupied_right p q x).mp hq
          exact disjoint i j (hi.trans hj.symm)
        exact ⟨rightLit x+1,by simp,by rw [not_right,hq]; rfl⟩
      · exact ⟨leftLit x+1,by simp,by rw [not_left,false_of_not_true hp]; rfl⟩
    · exact forward_sat (fun t => (steps t).1) (occupied_left p q) (not_left p q) x
    · exact forward_sat (fun t => (steps t).2) (occupied_right p q) (not_right p q) x


def graph : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [16, 17], [7, 8], [18, 19], [9, 20], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7, 17], [6, 7], [8, 9, 19], [8, 9], [9, 10], [0, 1]]
def initial : Cnf := walkEncoding graph 13 16

def additionalPart0 : Array (List ℕ) := #[
  [8, 12],
  [12, 16],
  [16, 20],
  [33, 79, 80],
  [24, 28],
  [32, 28],
  [20, 17, 24],
  [17, 24, 59],
  [8, 4, 1],
  [26, 30],
  [79, 83, 87],
  [59, 10, 24],
  [10, 24, 87],
  [36, 30],
  [30, 83, 87],
  [83, 87],
  [38, 31],
  [31, 84],
  [87],
  [30],
  [29],
  [38],
  [84],
  [32]
]

def additionalPart1 : Array (List ℕ) := #[
  [37],
  [27],
  [80],
  [40],
  [43],
  [2],
  [1],
  [4],
  [7],
  [22, 19],
  [19],
  [50, 10],
  [10],
  [9],
  [14],
  [12],
  []
]

def additional : Array (List ℕ) := additionalPart0 ++ additionalPart1

def hintsPart0 : Array (List (ℕ × ℕ)) := #[
  [(0, 52), (42, 56), (45, 0)],
  [(0, 52), (9, 9), (42, 56), (45, 0)],
  [(12, 13), (69, 0)],
  [(26, 35), (27, 36), (29, 39), (61, 0)],
  [(1, 66), (50, 65), (54, 69), (18, 21), (48, 61), (70, 16), (15, 0)],
  [(21, 25), (72, 0)],
  [(15, 60), (48, 0)],
  [(14, 19), (74, 20), (17, 23), (13, 15), (46, 10), (10, 0)],
  [(39, 49), (3, 44), (36, 0)],
  [(1, 66), (52, 70), (55, 0)],
  [(0, 52), (41, 55), (59, 77), (62, 81), (71, 33), (73, 28), (23, 31), (24, 72), (57, 36), (77, 26), (20, 25), (29, 39), (64, 42), (32, 41), (30, 0), (2, 3), (67, 6), (5, 5), (7, 58), (75, 17), (76, 8), (8, 11), (9, 12), (11, 15), (46, 0)],
  [(46, 14), (75, 17), (11, 13), (69, 0)],
  [(0, 52), (41, 55), (79, 59), (7, 7), (40, 51), (67, 2), (4, 46), (37, 0)],
  [(77, 26), (20, 25), (22, 34), (26, 33), (60, 77), (72, 28), (24, 72), (57, 0)],
  [(77, 26), (81, 36), (20, 25), (29, 39), (64, 42), (80, 10), (8, 9), (32, 41), (30, 0), (76, 4), (2, 3), (5, 7), (67, 0)],
  [(62, 81), (78, 79), (82, 30), (23, 29), (25, 74), (73, 32), (26, 35), (27, 36), (29, 39), (58, 0)],
  [(23, 29), (73, 32), (26, 35), (61, 79), (25, 74), (58, 0)],
  [(23, 29), (73, 32), (84, 38), (29, 37), (27, 80), (63, 40), (32, 43), (33, 0), (2, 3), (31, 0)],
  [(65, 85), (83, 83), (85, 31), (77, 26), (81, 36), (22, 34), (28, 38), (29, 0)],
  [(77, 26), (81, 36), (86, 87), (22, 34), (29, 39), (28, 82), (64, 42), (32, 41), (34, 2), (2, 1), (30, 0)],
  [(23, 31), (87, 0)],
  [(84, 31), (87, 0)],
  [(85, 31), (87, 0)],
  [(73, 28), (88, 0)]
]

def hintsPart1 : Array (List (ℕ × ℕ)) := #[
  [(29, 39), (84, 31), (87, 0)],
  [(20, 25), (72, 28), (88, 0)],
  [(91, 32), (92, 37), (27, 0)],
  [(92, 37), (94, 80), (63, 0)],
  [(32, 41), (95, 0)],
  [(89, 38), (96, 43), (31, 0)],
  [(2, 3), (97, 0)],
  [(90, 84), (98, 1), (66, 0)],
  [(5, 5), (99, 0)],
  [(16, 62), (49, 26), (93, 0)],
  [(14, 17), (70, 20), (101, 22), (17, 0)],
  [(97, 2), (100, 7), (4, 46), (37, 0)],
  [(100, 7), (103, 50), (40, 0)],
  [(8, 11), (104, 0)],
  [(102, 19), (104, 10), (10, 0)],
  [(68, 8), (105, 0)],
  [(106, 14), (107, 12), (11, 0)]
]

def hints : Array (List (ℕ × ℕ)) := hintsPart0 ++ hintsPart1

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
theorem checked0 : (List.range' 0 24).all (verify initial additional hints) = true := by
  decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
theorem checked24 : (List.range' 24 17).all (verify initial additional hints) = true := by
  decide +kernel

theorem in_range {a b i : ℕ} (lo : a ≤ i) (hi : i < a+b) : i ∈ List.range' a b := by
  simp only [List.mem_range']
  refine ⟨i-a,by omega,?_⟩
  change i=a+1*(i-a)
  omega

set_option maxRecDepth 22000 in
theorem every (i : ℕ) (hi : i < additional.size) : verify initial additional hints i = true := by
  have sz : additional.size = 41 := rfl
  rw [sz] at hi
  by_cases h0 : i < 24
  · exact List.all_eq_true.mp checked0 i (in_range (by omega) h0)
  exact List.all_eq_true.mp checked24 i (in_range (by omega) (by omega))

theorem certified : ¬ WalkPair graph 13 16 := by
  intro h
  obtain ⟨A,hA⟩ := pair_encoding h
  exact proof_unsat initial additional hints 40 (by decide +kernel)
    (by rfl) every A hA

end PEqualNP.Outside.L_lib_28352_aux

theorem PEqualNP.Outside.L_lib_28352 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [16, 17], [7, 8], [18, 19], [9, 20], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7, 17], [6, 7], [8, 9, 19], [8, 9], [9, 10], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 16 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  exact PEqualNP.Outside.L_lib_28352_aux.certified

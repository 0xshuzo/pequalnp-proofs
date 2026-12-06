import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3086_aux

abbrev Table (I : Type) := Set (I × I)
abbrev Gate (I : Type) := Table I × Table I × Bool

def row {I : Type} (a : Set I) : Table I := {p | p.1 ∈ a}
def col {I : Type} (a : Set I) : Table I := {p | p.2 ∈ a}
def free (I : Type) : Set (Table I) :=
  {z | (∃ a : Set I, z = row a) ∨ (∃ b : Set I, z = col b)}
def out {I : Type} (g : Gate I) : Table I :=
  if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
def step {I : Type} (A : Set (Table I)) (g : Gate I) : Set (Table I) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = out g}
def can {I : Type} (z : Table I) (s : Nat) : Prop :=
  ∃ gs : List (Gate I), gs.length ≤ s ∧ z ∈ gs.foldl step (free I)
def cover {I : Type} (z : Table I) (r : Nat) : Prop :=
  ∃ a b : Fin r → Set I, ∀ x y : I, (x,y) ∈ z ↔ ∃ i, x ∈ a i ∧ y ∈ b i

theorem row_free {I : Type} (s : Set I) : row s ∈ free I := Or.inl ⟨s,rfl⟩
theorem col_free {I : Type} (s : Set I) : col s ∈ free I := Or.inr ⟨s,rfl⟩

theorem step_mono {I : Type} {A B : Set (Table I)} (h : A ⊆ B) (g : Gate I) :
    step A g ⊆ step B g := by
  intro z hz
  rcases hz with hz | ⟨ha,hb,he⟩
  · exact Or.inl (h hz)
  · exact Or.inr ⟨h ha,h hb,he⟩

theorem carry {I : Type} (gs : List (Gate I)) (A : Set (Table I)) :
    A ⊆ gs.foldl step A := by
  induction gs generalizing A with
  | nil => exact le_rfl
  | cons g gs ih =>
    exact fun _ hz => ih (step A g) (Or.inl hz)

theorem fold_mono {I : Type} (gs : List (Gate I)) {A B : Set (Table I)} (h : A ⊆ B) :
    gs.foldl step A ⊆ gs.foldl step B := by
  induction gs generalizing A B with
  | nil => exact h
  | cons g gs ih => exact ih (step_mono h g)

def four {I : Type} (a b c : Table I) : List (Gate I) :=
  [(a,b,true), (a,b,false), (a∪b,c,true), (a∩b,(a∪b)∩c,false)]

theorem four_run {I : Type} {A : Set (Table I)} {a b c : Table I}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    ((a∩b)∪((a∪b)∩c)) ∈ (four a b c).foldl step A := by
  let A₁ := step A (a,b,true)
  let A₂ := step A₁ (a,b,false)
  let A₃ := step A₂ (a∪b,c,true)
  have h₁ : a∩b ∈ A₁ := Or.inr ⟨ha,hb,rfl⟩
  have h₂ : a∪b ∈ A₂ := Or.inr ⟨Or.inl ha,Or.inl hb,rfl⟩
  have h₃ : (a∪b)∩c ∈ A₃ := Or.inr ⟨h₂,Or.inl (Or.inl hc),rfl⟩
  change _ ∈ step A₃ (a∩b,(a∪b)∩c,false)
  exact Or.inr ⟨Or.inl (Or.inl h₁),h₃,rfl⟩

theorem four_end {I : Type} {a b c : Table I} {gs : List (Gate I)} {k : Nat}
    (hk : gs.length ≤ k)
    (ha : a ∈ gs.foldl step (free I)) (hb : b ∈ gs.foldl step (free I))
    (hc : c ∈ gs.foldl step (free I)) :
    can ((a∩b)∪((a∪b)∩c)) (k+4) := by
  refine ⟨gs ++ four a b c, ?_, ?_⟩
  · simp [four, hk]
  · rw [List.foldl_append]
    exact four_run ha hb hc

theorem mod_double {v d : Nat} (h : v < 2*d) :
    v%d = if v < d then v else v-d := by
  by_cases hv : v < d
  · rw [ite_eq_left hv, Nat.mod_eq_of_lt hv]
  · have hle : d ≤ v := by omega
    rw [ite_eq_right hv, Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]

def cmp {I : Type} (tie : Bool) (x y : I → Nat) : Table I :=
  {p | x p.1 < y p.2 ∨ tie = true ∧ x p.1 = y p.2}

theorem compare {I : Type} (tie : Bool) (k : Nat) (x y : I → Nat)
    (hx : ∀ i, x i < 2^k) (hy : ∀ i, y i < 2^k) :
    can (cmp tie x y) (4*k) := by
  induction k generalizing x y with
  | zero =>
    have e : cmp tie x y = row (if tie then Set.univ else ∅) := by
      ext p
      have h₁ : x p.1 = 0 := by simpa using hx p.1
      have h₂ : y p.2 = 0 := by simpa using hy p.2
      cases tie <;> simp [cmp, row, h₁, h₂]
    exact ⟨[], by simp, e ▸ row_free _⟩
  | succ k ih =>
    let d := 2^k
    have hd : 0 < d := by dsimp [d]; positivity
    let z := cmp tie (fun i => x i % d) (fun j => y j % d)
    let a := row {i | x i < d}
    let b := col {j | d ≤ y j}
    obtain ⟨gs,hlen,hz⟩ := ih (fun i => x i % d) (fun j => y j % d)
      (fun _ => Nat.mod_lt _ hd) (fun _ => Nat.mod_lt _ hd)
    have e : cmp tie x y = (a∩b)∪((a∪b)∩z) := by
      ext p
      have h₁ : x p.1 < 2*d := by simpa [d, pow_succ, Nat.mul_comm] using hx p.1
      have h₂ : y p.2 < 2*d := by simpa [d, pow_succ, Nat.mul_comm] using hy p.2
      change (x p.1 < y p.2 ∨ tie = true ∧ x p.1 = y p.2) ↔
        (x p.1 < d ∧ d ≤ y p.2) ∨ ((x p.1 < d ∨ d ≤ y p.2) ∧
          (x p.1 % d < y p.2 % d ∨ tie = true ∧ x p.1 % d = y p.2 % d))
      rw [mod_double h₁, mod_double h₂]
      by_cases hL : x p.1 < d
      · rw [ite_eq_left hL]
        by_cases hR : y p.2 < d
        · rw [ite_eq_left hR]
          simp [hL, Nat.not_le_of_gt hR]
        · rw [ite_eq_right hR]
          have hle : d ≤ y p.2 := by omega
          have hlt : x p.1 < y p.2 := by omega
          simp [hL, hle, hlt]
      · rw [ite_eq_right hL]
        by_cases hR : y p.2 < d
        · rw [ite_eq_left hR]
          have hn : ¬ x p.1 < y p.2 := by omega
          have he : x p.1 ≠ y p.2 := by omega
          simp [hL, Nat.not_le_of_gt hR, hn, he]
        · rw [ite_eq_right hR]
          have hle : d ≤ y p.2 := by omega
          have e₁ : x p.1-d < y p.2-d ↔ x p.1 < y p.2 := by omega
          have e₂ : x p.1-d = y p.2-d ↔ x p.1 = y p.2 := by omega
          simp [hL, hle, e₁, e₂]
    rw [e, show 4*(k+1)=4*k+4 by omega]
    exact four_end hlen (carry gs _ (row_free _)) (carry gs _ (col_free _)) hz

def dist {n : Nat} (i j : Fin n) : Nat := (j.val+n-i.val)%n
def band (n : Nat) : Table (Fin n) := {p | dist p.1 p.2 < (n+1)/2}

theorem dist_split {n : Nat} (i j : Fin n) :
    dist i j = if i.val ≤ j.val then j.val-i.val else j.val+n-i.val := by
  have hi := i.isLt
  have hj := j.isLt
  rw [dist, mod_double (by omega)]
  split <;> split <;> omega

theorem band_fast {n : Nat} (hn : 2 ≤ n) (k : Nat) (hk : n ≤ 2^k) :
    can (band n) (8*k+4) := by
  let a := (n+1)/2
  have ha : 0 < a ∧ a < n := by dsimp [a]; omega
  let shift (j : Fin n) := (j.val+n-a)%n
  let l := cmp true (fun i : Fin n => i.val) (fun j : Fin n => j.val)
  let u := cmp false (fun i : Fin n => n-1-i.val) (fun j : Fin n => n-1-shift j)
  let c := col {j : Fin n | j.val < a}
  obtain ⟨gs,hgs,hl⟩ := compare true k (fun i : Fin n => i.val) (fun j : Fin n => j.val)
    (fun i => i.isLt.trans_le hk) (fun j => j.isLt.trans_le hk)
  obtain ⟨hs,hhs,hu⟩ := compare false k (fun i : Fin n => n-1-i.val) (fun j : Fin n => n-1-shift j)
    (fun i => by have := i.isLt; omega) (fun j => by omega)
  have eq : band n = (l∩u)∪((l∪u)∩c) := by
    ext ⟨i,j⟩
    have hi := i.isLt
    have hj := j.isLt
    have hsh : shift j < n := Nat.mod_lt _ (by omega)
    have hsel : shift j = if j.val < a then j.val+n-a else j.val-a := by
      dsimp [shift]
      rw [mod_double (by omega)]
      split <;> split <;> omega
    change dist i j < a ↔
      ((i.val < j.val ∨ true = true ∧ i.val=j.val) ∧
        (n-1-i.val < n-1-shift j ∨ false = true ∧ n-1-i.val=n-1-shift j)) ∨
      (((i.val < j.val ∨ true = true ∧ i.val=j.val) ∨
        (n-1-i.val < n-1-shift j ∨ false = true ∧ n-1-i.val=n-1-shift j)) ∧ j.val<a)
    rw [dist_split]
    have hR : n-1-i.val < n-1-shift j ↔ shift j < i.val := by omega
    simp only [true_and, Bool.false_eq_true, false_and, or_false, hR]
    rw [hsel]
    split <;> split <;> omega
  rw [eq]
  apply four_end (gs := gs ++ hs)
  · simp only [List.length_append]; omega
  · rw [List.foldl_append]
    exact carry hs _ hl
  · rw [List.foldl_append]
    exact fold_mono hs (carry gs _) hu
  · exact carry (gs ++ hs) _ (col_free _)

theorem cover_rows {n : Nat} (z : Table (Fin n)) : cover z n := by
  refine ⟨fun i => {i}, fun i => {y | (i,y) ∈ z}, ?_⟩
  intro x y
  simp

theorem fooling {n r : Nat} (z : Table (Fin n)) (pick : Fin n → Fin n)
    (hd : ∀ i, (i,pick i) ∈ z)
    (hc : ∀ i j, i ≠ j → ¬ ((i,pick j) ∈ z ∧ (j,pick i) ∈ z))
    (h : cover z r) : n ≤ r := by
  classical
  obtain ⟨A,B,h⟩ := h
  choose f hf using fun i => (h i (pick i)).mp (hd i)
  have hi : Function.Injective f := by
    intro i j e
    by_contra ne
    have h₁ := hf i
    have h₂ := hf j
    rw [← e] at h₂
    exact hc i j ne ⟨(h _ _).mpr ⟨_,h₁.1,h₂.2⟩, (h _ _).mpr ⟨_,h₂.1,h₁.2⟩⟩
  simpa using Fintype.card_le_of_injective f hi

def rotate {n : Nat} (hn : 0 < n) (a : Nat) (j : Fin n) : Fin n :=
  ⟨(j.val+a)%n, Nat.mod_lt _ hn⟩

theorem dist_rotate {n : Nat} (hn : 0 < n) (a : Nat) (i j : Fin n) :
    dist i (rotate hn a j) = (dist i j+a)%n := by
  have hi := i.isLt
  change ((j.val+a)%n+n-i.val)%n = ((j.val+n-i.val)%n+a)%n
  calc
    _ = ((j.val+a)%n + (n-i.val))%n := by congr 1; omega
    _ = (j.val+a+(n-i.val))%n := Nat.mod_add_mod _ _ _
    _ = (j.val+n-i.val+a)%n := by congr 1; omega
    _ = _ := (Nat.mod_add_mod _ _ _).symm

theorem both_dist {n : Nat} {i j : Fin n} (h : i ≠ j) :
    dist i j + dist j i = n := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun he => h (Fin.ext he)
  rw [dist_split, dist_split]
  split <;> split <;> omega

theorem minimal {n : Nat} (hn : 2 ≤ n) (b : Bool) :
    IsLeast {r : Nat | cover (if b then band n else (band n)ᶜ) r} n := by
  let a := (n+1)/2
  have ha : 0 < a ∧ a < n := by dsimp [a]; omega
  have hceil : 2*a ≤ n+1 := by dsimp [a]; omega
  have hceil' : 2*(n-a) ≤ n+1 := by dsimp [a]; omega
  have hzero (i : Fin n) : dist i i = 0 := by rw [dist_split]; simp
  refine ⟨cover_rows _, ?_⟩
  intro r h
  cases b
  · let f := rotate (show 0<n by omega) a
    have he (i j : Fin n) : (i,f j) ∈ (band n)ᶜ ↔ dist i j < n-a := by
      change ¬ dist i (f j) < a ↔ dist i j < n-a
      have hD : dist i j < n := Nat.mod_lt _ (by omega)
      rw [dist_rotate, mod_double (by omega)]
      split <;> omega
    apply fooling ((band n)ᶜ) f _ _ h
    · intro i
      rw [he, hzero]
      omega
    · intro i j hij ht
      have hl := (he _ _).mp ht.1
      have hr := (he _ _).mp ht.2
      have hh := both_dist hij
      omega
  · apply fooling (band n) id _ _ h
    · intro i
      change dist i i < a
      rw [hzero]
      exact ha.1
    · intro i j hij ht
      change dist i j < a ∧ dist j i < a at ht
      have hh := both_dist hij
      omega

def agrees {I : Type} (S : Finset (Table I)) (p q : I × I) : Prop :=
  ∀ z ∈ S, p ∈ z ↔ q ∈ z

theorem flatten {I : Type} (gs : List (Gate I)) :
    ∀ U : Finset (Table I), (∀ z ∈ U, z ∈ gs.foldl step (free I)) →
    ∃ S : Finset (Table I), S.card ≤ U.card+gs.length ∧ (∀ z ∈ S, z ∈ free I) ∧
      ∀ p q, agrees S p q → agrees U p q := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro U h
    exact ⟨U, by simp, h, fun _ _ h => h⟩
  | append_singleton gs g ih =>
    intro U h
    let A := gs.foldl step (free I)
    have h' : ∀ z ∈ U, z ∈ step A g := by
      simpa only [A,List.foldl_append,List.foldl_cons,List.foldl_nil] using h
    by_cases hU : ∀ z ∈ U, z ∈ A
    · obtain ⟨S,hS,hf,hh⟩ := ih U hU
      exact ⟨S, by simp only [List.length_append,List.length_singleton]; omega, hf, hh⟩
    · push Not at hU
      obtain ⟨z,hz,hzA⟩ := hU
      obtain ⟨ha,hb,hzout⟩ := (h' z hz).resolve_left hzA
      subst z
      let V := insert g.1 (insert g.2.1 (U.erase (out g)))
      have hVA : ∀ w ∈ V, w ∈ A := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ha
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hb
        · have he := Finset.mem_erase.mp hw
          rcases h' w he.2 with hp | ⟨_,_,hh⟩
          · exact hp
          · exact (he.1 hh).elim
      have hVc : V.card ≤ U.card+1 := by
        have h₁ := Finset.card_insert_le g.1 (insert g.2.1 (U.erase (out g)))
        have h₂ := Finset.card_insert_le g.2.1 (U.erase (out g))
        have h₃ := Finset.card_erase_of_mem hz
        have hp := Finset.card_pos.mpr ⟨_,hz⟩
        change (insert g.1 (insert g.2.1 (U.erase (out g)))).card ≤ _
        omega
      obtain ⟨S,hS,hf,hh⟩ := ih V hVA
      refine ⟨S, by simp only [List.length_append,List.length_singleton]; omega, hf, ?_⟩
      intro p q hd w hw
      have hv := hh p q hd
      by_cases he : w = out g
      · subst w
        have h1 := hv g.1 (Finset.mem_insert_self _ _)
        have h2 := hv g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        rcases g with ⟨a,b,op⟩
        cases op <;> simp only [out, Bool.false_eq_true, ite_false, ite_true,
          Set.mem_inter_iff, Set.mem_union, h1, h2]
      · exact hv w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hw⟩)))

noncomputable def signatureCode {J : Type} [Fintype J] {k : Nat} (hk : Fintype.card J ≤ k) :
    (J → Bool) ↪ Fin (2^k) := by
  classical
  exact (Fintype.equivFinOfCardEq (by simp) : (J → Bool) ≃ Fin (2^(Fintype.card J))).toEmbedding.trans
    (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) hk))

theorem cover_by_rows {I J : Type} [Fintype J] {k : Nat} {z : Table I}
    (hk : Fintype.card J ≤ k) (sig : I → J → Bool)
    (h : ∀ x x' y, sig x = sig x' → ((x,y) ∈ z ↔ (x',y) ∈ z)) :
    cover z (2^k) := by
  let f (i : I) := signatureCode hk (sig i)
  refine ⟨fun i => {x | f x = i}, fun i => {y | ∃ x, f x = i ∧ (x,y) ∈ z}, ?_⟩
  intro x y
  constructor
  · intro hx
    exact ⟨f x,rfl,x,rfl,hx⟩
  · rintro ⟨i,hi,x',hi',hxy⟩
    exact (h x x' y ((signatureCode hk).injective (hi.trans hi'.symm))).mpr hxy

theorem cover_by_cols {I J : Type} [Fintype J] {k : Nat} {z : Table I}
    (hk : Fintype.card J ≤ k) (sig : I → J → Bool)
    (h : ∀ x y y', sig y = sig y' → ((x,y) ∈ z ↔ (x,y') ∈ z)) :
    cover z (2^k) := by
  let f (i : I) := signatureCode hk (sig i)
  refine ⟨fun i => {x | ∃ y, f y = i ∧ (x,y) ∈ z}, fun i => {y | f y = i}, ?_⟩
  intro x y
  constructor
  · intro hx
    exact ⟨f y,⟨y,rfl,hx⟩,rfl⟩
  · rintro ⟨i,⟨y',hi',hxy⟩,hi⟩
    exact (h x y y' ((signatureCode hk).injective (hi.trans hi'.symm))).mpr hxy

theorem circuit_cover {I : Type} (z : Table I) {s : Nat} (sz : can z s) (b : Bool) :
    cover (if b then z else zᶜ) (2^((s+1)/2)) := by
  classical
  obtain ⟨gs,hgs,hz⟩ := sz
  obtain ⟨S,hs,hf,hd⟩ := flatten gs {z} (by simpa using hz)
  let isRow (w : Table I) := ∃ a : Set I, w = row a
  let R := S.filter isRow
  let C := S.filter (fun w => ¬ isRow w)
  have hRC : R.card+C.card = S.card := Finset.card_filter_add_card_filter_not (s := S) isRow
  have hr (r : R) : ∃ a : Set I, r.val = row a := (Finset.mem_filter.mp r.property).2
  have hc (c : C) : ∃ a : Set I, c.val = col a :=
    (hf c.val (Finset.mem_filter.mp c.property).1).resolve_left (Finset.mem_filter.mp c.property).2
  choose A hA using hr
  choose B hB using hc
  let rs (x : I) (r : R) := decide (x ∈ A r)
  let cs (y : I) (c : C) := decide (y ∈ B c)
  have dep (p q : I × I) (ha : rs p.1 = rs q.1) (hb : cs p.2 = cs q.2) :
      p ∈ (if b then z else zᶜ) ↔ q ∈ (if b then z else zᶜ) := by
    have hh := hd p q (by
      intro w hw
      by_cases hw' : isRow w
      · let r : R := ⟨w,Finset.mem_filter.mpr ⟨hw,hw'⟩⟩
        have he : w = row (A r) := hA r
        rw [he]
        exact decide_eq_decide.mp (congrFun ha r)
      · let c : C := ⟨w,Finset.mem_filter.mpr ⟨hw,hw'⟩⟩
        have he : w = col (B c) := hB c
        rw [he]
        exact decide_eq_decide.mp (congrFun hb c))
    have he := hh z (Finset.mem_singleton_self _)
    cases b
    · exact not_congr he
    · exact he
  have hS : S.card ≤ s+1 := by simpa using hs.trans (by simp; omega)
  by_cases hR : R.card ≤ (s+1)/2
  · exact cover_by_rows (by simpa using hR) rs fun x x' y h => dep (x,y) (x',y) h rfl
  · exact cover_by_cols (by simpa using (show C.card ≤ (s+1)/2 by omega)) cs
      fun x y y' h => dep (x,y) (x,y') rfl h

theorem result (n : Nat) (hn : 2 ≤ n) :
    (∀ k : Nat, n ≤ 2^k → can (band n) (8*k+4)) ∧
    (∀ b : Bool, IsLeast {r : Nat | cover (if b then band n else (band n)ᶜ) r} n) ∧
    (∀ (z : Table (Fin n)) (s : Nat), can z s → ∀ b : Bool,
      cover (if b then z else zᶜ) (2 ^ ((s+1)/2))) :=
  ⟨band_fast hn, minimal hn, fun z _ hz b => circuit_cover z hz b⟩

end PEqualNP.Outside.L_lib_3086_aux

theorem PEqualNP.Outside.L_lib_3086 :
    ∀ n : Nat, 2 ≤ n →
  let I := Fin n
  let T := Set (I × I)
  let G := T × T × Bool
  let free : Set T := {z | (∃ a : Set I, z = {p | p.1 ∈ a}) ∨
                            (∃ b : Set I, z = {p | p.2 ∈ b})}
  let step := fun (A : Set T) (g : G) => A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧
    z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
  let can := fun (z : T) (s : Nat) => ∃ gs : List G, gs.length ≤ s ∧ z ∈ gs.foldl step free
  let cover := fun (z : T) (r : Nat) => ∃ a b : Fin r → Set I,
    ∀ x y : I, (x,y) ∈ z ↔ ∃ i, x ∈ a i ∧ y ∈ b i
  let band : T := {p | (p.2.val + n - p.1.val) % n < (n+1)/2}
  (∀ k : Nat, n ≤ 2^k → can band (8*k+4)) ∧
  (∀ b : Bool, IsLeast {r : Nat | cover (if b then band else bandᶜ) r} n) ∧
  (∀ (z : T) (s : Nat), can z s → ∀ b : Bool,
    cover (if b then z else zᶜ) (2 ^ ((s+1)/2))) := by
  exact L_lib_3086_aux.result

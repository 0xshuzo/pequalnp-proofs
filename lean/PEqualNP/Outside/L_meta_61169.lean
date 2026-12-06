import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_61169

theorem foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length
      = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons]; rw [ih]; simp; omega

theorem wires_len (gs : List Gate) (o : Nat) (x : List Bool) :
    (Circuit.wires ⟨gs, o⟩ x).length = x.length + gs.length :=
  foldl_len gs x

theorem wires_snoc (gs : List Gate) (g : Gate) (o o' : Nat) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], o⟩ x = Circuit.wires ⟨gs, o'⟩ x ++
      [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, o'⟩ x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

section Frame

variable {α : Type} (inp : α → List Bool) (b : Nat)

def Computes (k : Nat) (S : Set (α → Bool)) : Prop :=
  ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧ C.size ≤ k ∧
    ∀ s ∈ S, ∃ w < b + C.size, ∀ x, (C.wires (inp x)).getD w false = s x

variable {inp b}

theorem Computes.mono {k k' : Nat} {S S' : Set (α → Bool)} (h : Computes inp b k S)
    (hk : k ≤ k') (hS : S' ⊆ S) : Computes inp b k' S' := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  exact ⟨C, h1, h2, by omega, fun s hs => h4 s (hS hs)⟩

theorem base (hlen : ∀ x, (inp x).length = b) :
    Computes inp b 0 {s | ∃ w < b, s = fun x => (inp x).getD w false} := by
  refine ⟨⟨[], 0⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg; simp at hg
  · intro j hj; simp [Circuit.size] at hj
  · simp [Circuit.size]
  · rintro s ⟨w, hw, rfl⟩
    exact ⟨w, by simpa [Circuit.size] using hw, fun x => by simp [Circuit.wires]⟩

theorem gate (hlen : ∀ x, (inp x).length = b) {k : Nat} {S : Set (α → Bool)}
    (h : Computes inp b k S) (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (f g : α → Bool) (hf : f ∈ S) (hg : g ∈ S) :
    Computes inp b (k+1) (insert (fun x => op.eval [f x, g x]) S) := by
  obtain ⟨⟨gs, o⟩, hF, hR, hk, hS⟩ := h
  obtain ⟨wf, hwf, ef⟩ := hS f hf
  obtain ⟨wg, hwg, eg⟩ := hS g hg
  simp only [Circuit.size] at hwf hwg hk
  have hlenW : ∀ x, (Circuit.wires ⟨gs, o⟩ (inp x)).length = b + gs.length := by
    intro x; rw [wires_len, hlen]
  refine ⟨⟨gs ++ [⟨op, [wf, wg]⟩], 0⟩, ?_, ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.1 hg' with h' | h'
    · exact hF g' h'
    · simp at h'; subst h'; exact ⟨hop, by simp⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    unfold PEqualNP.MetaComplexity.NestedCover.gateAt at hi
    by_cases hjl : j < gs.length
    · rw [List.getD_append _ _ _ _ hjl] at hi
      exact hR j hjl i hi
    · have : j = gs.length := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (le_refl _)] at hi
      simp at hi
      rcases hi with rfl | rfl <;> omega
  · simp [Circuit.size]; omega
  · intro s hs
    rcases hs with rfl | hs
    · refine ⟨b + gs.length, by simp [Circuit.size], fun x => ?_⟩
      rw [wires_snoc gs _ 0 o, List.getD_append_right _ _ _ _ (by rw [hlenW]), hlenW,
        Nat.sub_self]
      simp only [List.map_cons, List.map_nil, ef, eg]
      rfl
    · obtain ⟨w, hw, e⟩ := hS s hs
      refine ⟨w, by simp [Circuit.size] at hw ⊢; omega, fun x => ?_⟩
      rw [wires_snoc gs _ 0 o, List.getD_append _ _ _ _ (by rw [hlenW]; exact hw)]
      exact e x

theorem gAnd (hlen : ∀ x, (inp x).length = b) {k : Nat} {S : Set (α → Bool)}
    (h : Computes inp b k S) {f g : α → Bool} (hf : f ∈ S) (hg : g ∈ S) :
    Computes inp b (k+1) (insert (fun x => f x && g x) S) := by
  have := gate hlen h GateOp.and (by simp) f g hf hg
  simpa [GateOp.eval] using this

theorem gOr (hlen : ∀ x, (inp x).length = b) {k : Nat} {S : Set (α → Bool)}
    (h : Computes inp b k S) {f g : α → Bool} (hf : f ∈ S) (hg : g ∈ S) :
    Computes inp b (k+1) (insert (fun x => f x || g x) S) := by
  have := gate hlen h GateOp.or (by simp) f g hf hg
  simpa [GateOp.eval] using this

theorem gNot (hlen : ∀ x, (inp x).length = b) {k : Nat} {S : Set (α → Bool)}
    (h : Computes inp b k S) {f : α → Bool} (hf : f ∈ S) :
    Computes inp b (k+1) (insert (fun x => !f x) S) := by
  have := gate hlen h GateOp.not (by simp) f f hf hf
  simpa [GateOp.eval] using this

theorem many {β : Type} (E : List β) (sig : β → α → Bool) (c : Nat) (S0 : Set (α → Bool))
    (hstep : ∀ e ∈ E, ∀ k S, S0 ⊆ S → Computes inp b k S →
      Computes inp b (k + c) (insert (sig e) S)) :
    ∀ k S, S0 ⊆ S → Computes inp b k S →
      Computes inp b (k + c * E.length) (S ∪ {s | ∃ e ∈ E, s = sig e}) := by
  induction E with
  | nil => intro k S _ h; simpa using h
  | cons e E ih =>
    intro k S hS h
    have h1 := hstep e (by simp) k S hS h
    have h2 := ih (fun e he => hstep e (by simp [he])) (k + c) _
      (hS.trans (Set.subset_insert _ _)) h1
    refine h2.mono (by simp [Nat.mul_succ]; omega) ?_
    rintro s (hs | ⟨e', he', rfl⟩)
    · exact Or.inl (Set.mem_insert_of_mem _ hs)
    · simp at he'
      rcases he' with rfl | he'
      · exact Or.inl (Set.mem_insert _ _)
      · exact Or.inr ⟨e', he', rfl⟩

theorem foldAnd (hlen : ∀ x, (inp x).length = b) (L : List (α → Bool)) :
    ∀ k S acc, (∀ s ∈ L, s ∈ S) → acc ∈ S → Computes inp b k S →
      Computes inp b (k + L.length) (insert (fun x => acc x && L.all (fun s => s x)) S) := by
  induction L with
  | nil => intro k S acc _ ha h; simpa [Set.insert_eq_of_mem ha] using h
  | cons s L ih =>
    intro k S acc hL ha h
    have h1 := gAnd hlen h ha (hL s (by simp))
    have h2 := ih (k+1) _ _ (fun s' hs' => Set.mem_insert_of_mem _ (hL s' (by simp [hs'])))
      (Set.mem_insert _ _) h1
    refine h2.mono (by simp; omega) ?_
    intro f hf
    rcases hf with rfl | hf
    · left; funext x; simp [Bool.and_assoc]
    · exact Or.inr (Set.mem_insert_of_mem _ hf)

end Frame

section Problem

variable {N : Nat}

def inz (x : Fin 3 → Finset (Fin N)) : List Bool :=
  (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]

def bit (i : Fin 3) (j : Fin N) (x : Fin 3 → Finset (Fin N)) : Bool := decide (j ∈ x i)

theorem inz_eq (x : Fin 3 → Finset (Fin N)) :
    inz x = List.ofFn (fun j => bit 0 j x) ++ (List.ofFn (fun j => bit 1 j x) ++
      (List.ofFn (fun j => bit 2 j x) ++ [false, true])) := by
  simp [inz, List.ofFn_succ, bit]

theorem inz_len (x : Fin 3 → Finset (Fin N)) : (inz x).length = 3*N+2 := by
  rw [inz_eq]; simp; omega

theorem getD_ofFn_app {n : Nat} (f : Fin n → Bool) (r : List Bool) (j : Nat) :
    (List.ofFn f ++ r).getD j false = if h : j < n then f ⟨j, h⟩ else r.getD (j - n) false := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h)]; simp [h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]; simp

theorem inz_bit (x : Fin 3 → Finset (Fin N)) (i : Fin 3) (j : Fin N) :
    (inz x).getD (i.val*N + j.val) false = bit i j x := by
  rw [inz_eq]
  fin_cases i
  · simp only [getD_ofFn_app]; simp [j.isLt]
  · have : ¬ N + j.val < N := by omega
    simp only [getD_ofFn_app]; simp [this, j.isLt]
  · have h1 : ¬ 2*N + j.val < N := by omega
    have h2 : ¬ 2*N + j.val - N < N := by omega
    have h3 : 2*N + j.val - N - N = j.val := by omega
    simp only [getD_ofFn_app]; simp [h1, h2, h3, j.isLt]

theorem inz_const (x : Fin 3 → Finset (Fin N)) :
    (inz x).getD (3*N) false = false ∧ (inz x).getD (3*N+1) false = true := by
  rw [inz_eq]
  have h1 : ¬ 3*N < N := by omega
  have h2 : ¬ 3*N - N < N := by omega
  have h3 : ¬ 3*N - N - N < N := by omega
  have h4 : 3*N - N - N - N = 0 := by omega
  have g1 : ¬ 3*N+1 < N := by omega
  have g2 : ¬ 3*N+1 - N < N := by omega
  have g3 : ¬ 3*N+1 - N - N < N := by omega
  have g4 : 3*N+1 - N - N - N = 1 := by omega
  simp only [getD_ofFn_app]; simp [h1, h2, h3, h4, g1, g2, g3, g4]

def Base (N : Nat) : Set ((Fin 3 → Finset (Fin N)) → Bool) :=
  {s | ∃ w < 3*N+2, s = fun x => (inz x).getD w false}

theorem bit_base (i : Fin 3) (j : Fin N) : bit i j ∈ Base N := by
  refine ⟨i.val*N + j.val, ?_, ?_⟩
  · have := i.isLt; have := j.isLt
    have : i.val*N + j.val < 2*N + N := by
      have : i.val*N ≤ 2*N := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  · funext x; rw [inz_bit]

theorem false_base : (fun _ => false : (Fin 3 → Finset (Fin N)) → Bool) ∈ Base N :=
  ⟨3*N, by omega, by funext x; rw [(inz_const x).1]⟩

theorem true_base : (fun _ => true : (Fin 3 → Finset (Fin N)) → Bool) ∈ Base N :=
  ⟨3*N+1, by omega, by funext x; rw [(inz_const x).2]⟩

abbrev Comp (N k : Nat) (S : Set ((Fin 3 → Finset (Fin N)) → Bool)) : Prop :=
  Computes (inz (N := N)) (3*N+2) k S

theorem hlenz : ∀ x : Fin 3 → Finset (Fin N), (inz x).length = 3*N+2 := inz_len

theorem comp_base : Comp N 0 (Base N) := base hlenz

end Problem

section Pin

variable {q d : Nat}

def pinM (q d : Nat) (X : Fin d → Bool) : Fin 3 → Finset (Fin (q+d)) := fun i =>
    Finset.univ.filter (fun j : Fin (q+d) =>
      if i.val = 0 then (d ≤ j.val ∧ j.val < q) ∨
        ∃ h : Fin d, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = q+h.val)
      else j.val < q)

theorem mem_lo (hdq : d ≤ q) (X : Fin d → Bool) (j : Fin (q+d)) (hj : j.val < d) :
    j ∈ pinM q d X 0 ↔ X ⟨j.val, hj⟩ = false := by
  simp only [pinM, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, if_true]
  constructor
  · rintro (h1 | ⟨h, ⟨hX, hjh⟩ | ⟨hX, hjh⟩⟩)
    · omega
    · obtain ⟨hv, hh⟩ := h
      have : hv = j.val := by simp at hjh; omega
      subst this; exact hX
    · omega
  · intro hX; right; exact ⟨⟨j.val, hj⟩, Or.inl ⟨hX, rfl⟩⟩

theorem mem_hi (hdq : d ≤ q) (X : Fin d → Bool) (j : Fin (q+d)) (hj : q ≤ j.val) :
    j ∈ pinM q d X 0 ↔ X ⟨j.val - q, by omega⟩ = true := by
  simp only [pinM, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, if_true]
  constructor
  · rintro (h1 | ⟨h, ⟨hX, hjh⟩ | ⟨hX, hjh⟩⟩)
    · omega
    · omega
    · obtain ⟨hv, hh⟩ := h
      have : hv = j.val - q := by simp at hjh; omega
      subst this; exact hX
  · intro hX; right; exact ⟨⟨j.val - q, by omega⟩, Or.inr ⟨hX, by simp; omega⟩⟩

theorem mem_mid (X : Fin d → Bool) (j : Fin (q+d)) (h1 : d ≤ j.val) (h2 : j.val < q) :
    j ∈ pinM q d X 0 := by
  simp only [pinM, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, if_true]
  exact Or.inl ⟨h1, h2⟩

theorem mem_other (X : Fin d → Bool) (i : Fin 3) (hi : i.val ≠ 0) (j : Fin (q+d)) :
    j ∈ pinM q d X i ↔ j.val < q := by
  simp [pinM, hi]

def cond (q d : Nat) (e : Fin 3 × Fin (q+d)) (x : Fin 3 → Finset (Fin (q+d))) : Bool :=
  if e.1.val = 0 then
    (if h : e.2.val < d then
      (bit 0 e.2 x || bit 0 ⟨e.2.val+q, by omega⟩ x) && !(bit 0 e.2 x && bit 0 ⟨e.2.val+q, by omega⟩ x)
     else if e.2.val < q then bit 0 e.2 x else true)
  else (if e.2.val < q then bit e.1 e.2 x else !bit e.1 e.2 x)

theorem pin_iff (hdq : d ≤ q) (x : Fin 3 → Finset (Fin (q+d))) :
    (∃ X, x = pinM q d X) ↔ ∀ e, cond q d e x = true := by
  constructor
  · rintro ⟨X, rfl⟩ ⟨i, j⟩
    by_cases hi : i.val = 0
    · have hi' : i = 0 := Fin.ext hi
      subst hi'
      by_cases hj : j.val < d
      · have a := mem_lo hdq X j hj
        have c := mem_hi hdq X ⟨j.val+q, by omega⟩ (by simp)
        have hh : (⟨(⟨j.val+q, by omega⟩ : Fin (q+d)).val - q, by simp; omega⟩ : Fin d)
            = ⟨j.val, hj⟩ := Fin.ext (by simp)
        rw [hh] at c
        simp only [cond, Fin.val_zero, if_true, dif_pos hj, bit]
        cases hX : X ⟨j.val, hj⟩ <;> simp_all
      · by_cases hq : j.val < q
        · simp [cond, hj, hq, bit, mem_mid X j (by omega) hq]
        · simp [cond, hj, hq]
    · by_cases hq : j.val < q
      · simp [cond, hi, hq, bit, (mem_other X i hi j).2 hq]
      · simp [cond, hi, hq, bit, mem_other X i hi j]
  · intro hc
    refine ⟨fun h => decide ((⟨q + h.val, by omega⟩ : Fin (q+d)) ∈ x 0), ?_⟩
    funext i
    ext j
    by_cases hi : i.val = 0
    · have hi' : i = 0 := Fin.ext hi
      subst hi'
      have hcj := hc (0, j)
      by_cases hj : j.val < d
      · rw [mem_lo hdq _ j hj]
        simp only [cond, Fin.val_zero, if_true, dif_pos hj, bit] at hcj
        have e1 : (⟨j.val+q, by omega⟩ : Fin (q+d)) = ⟨q + j.val, by omega⟩ := Fin.ext (by simp; omega)
        rw [e1] at hcj
        by_cases h1 : j ∈ x 0 <;> by_cases h2 : (⟨q + j.val, by omega⟩ : Fin (q+d)) ∈ x 0 <;>
          simp_all
      · by_cases hq : j.val < q
        · simp only [cond, Fin.val_zero, if_true, dif_neg hj, if_pos hq, bit,
            decide_eq_true_eq] at hcj
          simp [hcj, mem_mid _ j (by omega) hq]
        · rw [mem_hi hdq _ j (by omega)]
          have e1 : (⟨q + (j.val - q), by omega⟩ : Fin (q+d)) = j := Fin.ext (by simp; omega)
          simp [e1]
    · have hcj := hc (i, j)
      rw [mem_other _ i hi j]
      by_cases hq : j.val < q
      · simp only [cond, hi, if_false, if_pos hq, bit, decide_eq_true_eq] at hcj
        simp [hcj, hq]
      · simp only [cond, hi, if_false, if_neg hq, bit, Bool.not_eq_true',
          decide_eq_false_iff_not] at hcj
        simp [hcj, hq]

end Pin

section Scan

variable {N : Nat}

abbrev Sig (N : Nat) := (Fin 3 → Finset (Fin N)) → Bool

theorem eAnd {k : Nat} {S : Set (Sig N)} (h : Comp N k S) {f g : Sig N} (hf : f ∈ S)
    (hg : g ∈ S) : ∃ S', S ⊆ S' ∧ Comp N (k+1) S' ∧ (fun x => f x && g x) ∈ S' :=
  ⟨_, Set.subset_insert _ _, gAnd hlenz h hf hg, Set.mem_insert _ _⟩

theorem eOr {k : Nat} {S : Set (Sig N)} (h : Comp N k S) {f g : Sig N} (hf : f ∈ S)
    (hg : g ∈ S) : ∃ S', S ⊆ S' ∧ Comp N (k+1) S' ∧ (fun x => f x || g x) ∈ S' :=
  ⟨_, Set.subset_insert _ _, gOr hlenz h hf hg, Set.mem_insert _ _⟩

theorem eNot {k : Nat} {S : Set (Sig N)} (h : Comp N k S) {f : Sig N} (hf : f ∈ S) :
    ∃ S', S ⊆ S' ∧ Comp N (k+1) S' ∧ (fun x => !f x) ∈ S' :=
  ⟨_, Set.subset_insert _ _, gNot hlenz h hf, Set.mem_insert _ _⟩

theorem toInsert {k k' : Nat} {S : Set (Sig N)} {f : Sig N}
    (h : ∃ S', S ⊆ S' ∧ Comp N k S' ∧ f ∈ S') (hk : k ≤ k') : Comp N k' (insert f S) := by
  obtain ⟨S', h1, h2, h3⟩ := h
  exact h2.mono hk (Set.insert_subset h3 h1)

def lv (t : Fin 3 → Fin N) : Sig N := fun x => bit 0 (t 0) x && bit 1 (t 1) x && bit 2 (t 2) x

theorem lv_iff (t : Fin 3 → Fin N) (x : Fin 3 → Finset (Fin N)) :
    lv t x = true ↔ ∀ i, t i ∈ x i := by
  simp [lv, bit, Fin.forall_fin_succ, and_assoc]

def upd (acc : Fin 3 → Fin N → Sig N) (t : Fin 3 → Fin N) (f : Sig N) :
    Fin 3 → Fin N → Sig N :=
  fun i j => if j = t i then (fun x => acc i j x || f x) else acc i j

def scanP : Sig N → List (Fin 3 → Fin N) → Sig N
  | p, [] => p
  | p, t :: l => scanP (fun x => p x || lv t x) l

def scanA : Sig N → (Fin 3 → Fin N → Sig N) → List (Fin 3 → Fin N) → Fin 3 → Fin N → Sig N
  | _, acc, [] => acc
  | p, acc, t :: l => scanA (fun x => p x || lv t x) (upd acc t (fun x => lv t x && !p x)) l

theorem scan_build : ∀ (l : List (Fin 3 → Fin N)) (k : Nat) (S : Set (Sig N)) (p : Sig N)
    (acc : Fin 3 → Fin N → Sig N), Base N ⊆ S → p ∈ S → (∀ i j, acc i j ∈ S) → Comp N k S →
    ∃ S', S ⊆ S' ∧ Comp N (k + 8*l.length) S' ∧ scanP p l ∈ S' ∧
      ∀ i j, scanA p acc l i j ∈ S' := by
  intro l
  induction l with
  | nil =>
    intro k S p acc _ hp hacc h
    exact ⟨S, subset_rfl, by simpa using h, hp, hacc⟩
  | cons t l ih =>
    intro k S p acc hB hp hacc h
    obtain ⟨S1, s1, h1, m1⟩ := eAnd h (hB (bit_base 0 (t 0))) (hB (bit_base 1 (t 1)))
    obtain ⟨S2, s2, h2, m2⟩ := eAnd h1 m1 (s1 (hB (bit_base 2 (t 2))))
    have L2 : S ⊆ S2 := s1.trans s2
    obtain ⟨S3, s3, h3, m3⟩ := eNot h2 (L2 hp)
    obtain ⟨S4, s4, h4, m4⟩ := eAnd h3 (s3 m2) m3
    have L4 : S ⊆ S4 := L2.trans (s3.trans s4)
    obtain ⟨S5, s5, h5, m5⟩ := eOr h4 (L4 hp) (s4 (s3 m2))
    obtain ⟨S6, s6, h6, m6⟩ := eOr h5 (s5 (L4 (hacc 0 (t 0)))) (s5 m4)
    obtain ⟨S7, s7, h7, m7⟩ := eOr h6 (s6 (s5 (L4 (hacc 1 (t 1))))) (s6 (s5 m4))
    obtain ⟨S8, s8, h8, m8⟩ := eOr h7 (s7 (s6 (s5 (L4 (hacc 2 (t 2)))))) (s7 (s6 (s5 m4)))
    have L8 : S ⊆ S8 := L4.trans (s5.trans (s6.trans (s7.trans s8)))
    have hacc' : ∀ i j, upd acc t (fun x => lv t x && !p x) i j ∈ S8 := by
      intro i j
      unfold upd
      by_cases hj : j = t i
      · subst hj
        rw [if_pos rfl]
        fin_cases i
        · exact s8 (s7 m6)
        · exact s8 m7
        · exact m8
      · rw [if_neg hj]; exact L8 (hacc i j)
    obtain ⟨S', s', h', mp, ma⟩ := ih (k+8) S8 _ _ (fun s hs => L8 (hB hs))
      (s8 (s7 (s6 m5))) hacc' (by simpa using h8)
    refine ⟨S', L8.trans s', h'.mono (by simp; omega) subset_rfl, mp, ma⟩

theorem scanP_iff : ∀ (l : List (Fin 3 → Fin N)) (p : Sig N) (x : Fin 3 → Finset (Fin N)),
    scanP p l x = true ↔ p x = true ∨ ∃ t ∈ l, lv t x = true := by
  intro l
  induction l with
  | nil => intro p x; simp [scanP]
  | cons t l ih =>
    intro p x
    rw [scanP, ih]
    simp only [Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    tauto

theorem scanA_iff (rk : (Fin 3 → Fin N) → Nat) : ∀ (l : List (Fin 3 → Fin N)),
    l.Pairwise (fun a b => rk a < rk b) → ∀ (p : Sig N) (acc : Fin 3 → Fin N → Sig N)
    (i : Fin 3) (j : Fin N) (x : Fin 3 → Finset (Fin N)),
    scanA p acc l i j x = true ↔ acc i j x = true ∨ (p x = false ∧ ∃ t ∈ l, t i = j ∧
      lv t x = true ∧ ∀ u ∈ l, lv u x = true → rk t ≤ rk u) := by
  intro l
  induction l with
  | nil => intro _ p acc i j x; simp [scanA]
  | cons t l ih =>
    intro hl p acc i j x
    rw [List.pairwise_cons] at hl
    rw [scanA, ih hl.2]
    simp only [upd, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp, Bool.or_eq_false_iff]
    constructor
    · rintro (h | ⟨⟨hp, ht⟩, t', ht', h1, h2, h3⟩)
      · by_cases hj : j = t i
        · rw [if_pos hj] at h
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
          rcases h with h | ⟨h, h'⟩
          · exact Or.inl h
          · refine Or.inr ⟨h', Or.inl ⟨hj.symm, h, ?_, ?_⟩⟩
            · exact fun _ => Nat.le_refl _
            · intro u hu _; exact le_of_lt (hl.1 u hu)
        · rw [if_neg hj] at h; exact Or.inl h
      · refine Or.inr ⟨hp, Or.inr ⟨t', ht', h1, h2, ?_, h3⟩⟩
        intro h; rw [h] at ht; exact absurd ht (by simp)
    · rintro (h | ⟨hp, ⟨h1, h2, _, _⟩ | ⟨t', ht', h1, h2, h3, h4⟩⟩)
      · left
        by_cases hj : j = t i
        · rw [if_pos hj]; simp [h]
        · rw [if_neg hj]; exact h
      · left
        rw [if_pos h1.symm]; simp [h2, hp]
      · have hlt := hl.1 t' ht'
        have hlt' : lv t x = false := by
          by_contra hc
          have := h3 (by simpa using hc)
          omega
        by_cases hj : j = t i
        · rw [if_pos hj]
          right; exact ⟨⟨hp, hlt'⟩, t', ht', h1, h2, h4⟩
        · rw [if_neg hj]
          right; exact ⟨⟨hp, hlt'⟩, t', ht', h1, h2, h4⟩

end Scan

section Assemble

variable {q d : Nat}

def allE (N : Nat) : List (Fin 3 × Fin N) := List.finRange 3 ×ˢ List.finRange N

theorem univ_len (N : Nat) : (allE N).length = 3*N := by
  simp [allE, List.length_product]

theorem mem_allE {N : Nat} (e : Fin 3 × Fin N) : e ∈ allE N := by
  obtain ⟨i, j⟩ := e
  simp [allE]

def condList (q d : Nat) : List (Sig (q+d)) :=
  (allE (q+d)).map (cond q d)

def pinS (q d : Nat) : Sig (q+d) := fun x => true && (condList q d).all (fun s => s x)

theorem pinS_iff (hdq : d ≤ q) (x : Fin 3 → Finset (Fin (q+d))) :
    pinS q d x = true ↔ ∃ X, x = pinM q d X := by
  rw [pin_iff hdq]
  simp only [pinS, condList, Bool.true_and, List.all_eq_true, List.mem_map]
  constructor
  · intro h e; exact h _ ⟨e, mem_allE e, rfl⟩
  · rintro h _ ⟨e, _, rfl⟩; exact h e

theorem cond_step (e : Fin 3 × Fin (q+d)) : ∀ k S, Base (q+d) ⊆ S → Comp (q+d) k S →
    Comp (q+d) (k+4) (insert (cond q d e) S) := by
  intro k S hB h
  obtain ⟨i, j⟩ := e
  by_cases hi : i.val = 0
  · by_cases hj : j.val < d
    · have ha := hB (bit_base 0 j)
      have hc := hB (bit_base 0 (⟨j.val+q, by omega⟩ : Fin (q+d)))
      obtain ⟨S1, s1, h1, m1⟩ := eOr h ha hc
      obtain ⟨S2, s2, h2, m2⟩ := eAnd h1 (s1 ha) (s1 hc)
      obtain ⟨S3, s3, h3, m3⟩ := eNot h2 m2
      obtain ⟨S4, s4, h4, m4⟩ := eAnd h3 (s3 (s2 m1)) m3
      have e : cond q d (i, j) = fun x => (bit 0 j x || bit 0 ⟨j.val+q, by omega⟩ x) &&
          !(bit 0 j x && bit 0 ⟨j.val+q, by omega⟩ x) := by
        funext x; simp [cond, hi, hj]
      rw [e]
      exact h4.mono (le_refl _) (Set.insert_subset m4 (s1.trans (s2.trans (s3.trans s4))))
    · by_cases hq : j.val < q
      · have e : cond q d (i, j) = bit 0 j := by funext x; simp [cond, hi, hj, hq]
        rw [e, Set.insert_eq_of_mem (hB (bit_base 0 j))]
        exact h.mono (by omega) subset_rfl
      · have e : cond q d (i, j) = fun _ => true := by funext x; simp [cond, hi, hj, hq]
        rw [e, Set.insert_eq_of_mem (hB true_base)]
        exact h.mono (by omega) subset_rfl
  · by_cases hq : j.val < q
    · have e : cond q d (i, j) = bit i j := by funext x; simp [cond, hi, hq]
      rw [e, Set.insert_eq_of_mem (hB (bit_base i j))]
      exact h.mono (by omega) subset_rfl
    · have e : cond q d (i, j) = fun x => !bit i j x := by funext x; simp [cond, hi, hq]
      rw [e]
      exact toInsert (eNot h (hB (bit_base i j))) (by omega)

theorem pin_build : ∃ S, Base (q+d) ⊆ S ∧ Comp (q+d) (15*(q+d)) S ∧ pinS q d ∈ S := by
  have h1 := many (inp := inz (N := q+d)) (b := 3*(q+d)+2)
    (allE (q+d)) (cond q d) 4 (Base (q+d))
    (fun e _ => cond_step e) 0 (Base (q+d)) subset_rfl comp_base
  have h2 := foldAnd hlenz (condList q d) _ _ (fun _ => true)
    (fun s hs => by
      simp only [condList, List.mem_map] at hs
      obtain ⟨e, he, rfl⟩ := hs
      exact Or.inr ⟨e, he, rfl⟩)
    (Or.inl true_base) h1
  refine ⟨_, fun s hs => Set.mem_insert_of_mem _ (Or.inl hs), h2.mono ?_ subset_rfl,
    Set.mem_insert _ _⟩
  simp [condList, univ_len]; omega

def sel (l : List (Fin 3 → Fin (q+d))) : Fin 3 → Fin (q+d) → Sig (q+d) :=
  scanA (fun _ => false) (fun _ _ _ => false) l

def repS (q d : Nat) (l : List (Fin 3 → Fin (q+d))) (e : Fin 3 × Fin (q+d)) : Sig (q+d) :=
  fun x => (pinS q d x && bit e.1 e.2 x) || ((!pinS q d x) && sel l e.1 e.2 x)

theorem build (l : List (Fin 3 → Fin (q+d))) :
    ∃ S, Comp (q+d) (24*(q+d) + 8*l.length + 1) S ∧ scanP (fun _ => false) l ∈ S ∧
      ∀ i j, repS q d l (i, j) ∈ S := by
  obtain ⟨S1, hB, h1, mp⟩ := pin_build (q := q) (d := d)
  obtain ⟨S2, s2, h2, mnp⟩ := eNot h1 mp
  obtain ⟨S3, s3, h3, mP, mA⟩ := scan_build l _ S2 (fun _ => false) (fun _ _ _ => false)
    (hB.trans s2) (s2 (hB false_base)) (fun _ _ => s2 (hB false_base)) h2
  have L : S1 ⊆ S3 := s2.trans s3
  have h4 := many (inp := inz (N := q+d)) (b := 3*(q+d)+2)
    (allE (q+d)) (repS q d l) 3
    (S3) (fun e _ k S hS h => by
      have a1 := eAnd h (hS (L mp)) (hS (L (hB (bit_base e.1 e.2))))
      obtain ⟨T1, t1, g1, n1⟩ := a1
      obtain ⟨T2, t2, g2, n2⟩ := eAnd g1 (t1 (hS (s3 mnp))) (t1 (hS (mA e.1 e.2)))
      obtain ⟨T3, t3, g3, n3⟩ := eOr g2 (t2 n1) n2
      exact g3.mono (by omega) (Set.insert_subset n3 (t1.trans (t2.trans t3))))
    _ S3 subset_rfl h3
  refine ⟨_, h4.mono ?_ subset_rfl, Or.inl mP, fun i j => Or.inr ⟨(i, j), mem_allE _, rfl⟩⟩
  rw [univ_len]; omega

end Assemble

section Final

theorem split_eq {N a a' c c' : Nat} (ha : a < N) (ha' : a' < N) (h : a + N*c = a' + N*c') :
    a = a' ∧ c = c' := by
  have hN : 0 < N := by omega
  have h1 := congrArg (· % N) h
  have h2 := congrArg (· / N) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h1
  simp only [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha'] at h2
  omega

theorem rank_inj {N : Nat} (t u : Fin 3 → Fin N)
    (h : (t 0).val+N*((t 1).val+N*(t 2).val) = (u 0).val+N*((u 1).val+N*(u 2).val)) : t = u := by
  obtain ⟨e0, h'⟩ := split_eq (t 0).isLt (u 0).isLt h
  obtain ⟨e1, e2⟩ := split_eq (t 1).isLt (u 1).isLt h'
  funext i
  fin_cases i
  · exact Fin.ext e0
  · exact Fin.ext e1
  · exact Fin.ext e2

theorem width_logic {N d : Nat} (pin : (Fin d → Bool) → Fin 3 → Finset (Fin N))
    (live : (Fin 3 → Finset (Fin N)) → Finset (Fin 3 → Fin N))
    (rank : (Fin 3 → Fin N) → Nat) (hinj : ∀ t u, rank t = rank u → t = u)
    (hne : ∀ X, ∃ j, j ∈ pin X 1)
    (rep : (Fin 3 → Finset (Fin N)) → Fin 3 → Fin N → Prop)
    (hrep : ∀ x i j, rep x i j ↔ ((∃ X, x = pin X) ∧ j ∈ x i) ∨
      ((¬∃ X, x = pin X) ∧ ∃ t ∈ live x, t i = j ∧ ∀ u ∈ live x, rank t ≤ rank u))
    (w : Nat) (hw : 0 < w) :
    ((∀ x, ∃ W : Finset (Fin 3 → Fin N), W ⊆ live x ∧ W.card ≤ w ∧
        (W.Nonempty ↔ (live x).Nonempty) ∧ ∀ i j, rep x i j ↔ ∃ t ∈ W, t i = j) ↔
      ∀ X : Fin d → Bool, ∃ W : Finset (Fin 3 → Fin N), W ⊆ live (pin X) ∧ W.card ≤ w ∧
        ∀ i j, j ∈ pin X i ↔ ∃ t ∈ W, t i = j) := by
  constructor
  · intro H X
    obtain ⟨W, h1, h2, _, h4⟩ := H (pin X)
    refine ⟨W, h1, h2, fun i j => ?_⟩
    rw [← h4, hrep]
    constructor
    · intro hj; exact Or.inl ⟨⟨X, rfl⟩, hj⟩
    · rintro (⟨_, hj⟩ | ⟨hn, _⟩)
      · exact hj
      · exact absurd ⟨X, rfl⟩ hn
  · intro G x
    by_cases hp : ∃ X, x = pin X
    · obtain ⟨X, rfl⟩ := hp
      obtain ⟨W, h1, h2, h3⟩ := G X
      have hW : W.Nonempty := by
        obtain ⟨j, hj⟩ := hne X
        obtain ⟨t, ht, _⟩ := (h3 1 j).1 hj
        exact ⟨t, ht⟩
      refine ⟨W, h1, h2, ⟨fun _ => hW.mono h1, fun _ => hW⟩, fun i j => ?_⟩
      rw [hrep, ← h3]
      constructor
      · rintro (⟨_, hj⟩ | ⟨hn, _⟩)
        · exact hj
        · exact absurd ⟨X, rfl⟩ hn
      · intro hj; exact Or.inl ⟨⟨X, rfl⟩, hj⟩
    · by_cases hl : (live x).Nonempty
      · obtain ⟨t0, ht0, hmin⟩ := Finset.exists_min_image (live x) rank hl
        refine ⟨{t0}, by simpa using ht0, by simp; omega,
          ⟨fun _ => hl, fun _ => Finset.singleton_nonempty _⟩, fun i j => ?_⟩
        rw [hrep]
        simp only [hp, false_and, false_or, not_false_eq_true, true_and, Finset.mem_singleton,
          exists_eq_left]
        constructor
        · rintro ⟨t, ht, htj, htm⟩
          have : t = t0 := hinj _ _ (le_antisymm (htm t0 ht0) (hmin t ht))
          subst this; exact htj
        · intro h; exact ⟨t0, ht0, h, hmin⟩
      · refine ⟨∅, by simp, by simp, ⟨fun h => absurd h (by simp), fun h => absurd h hl⟩,
          fun i j => ?_⟩
        rw [hrep]
        simp only [hp, false_and, false_or, Finset.notMem_empty, false_and, exists_false,
          iff_false, not_and, not_exists]
        intro _ t ht
        exact absurd ⟨t, ht⟩ hl

end Final

end PEqualNP.Outside.L_meta_61169

theorem PEqualNP.Outside.L_meta_61169 :
∀ (q d : Nat), 0 < q → d ≤ q →
  let N := q+d
  let T := Fin 3 → Fin N
  let M := Fin 3 → Finset (Fin N)
  let pin := fun (X : Fin d → Bool) (i : Fin 3) =>
    Finset.univ.filter (fun j : Fin N =>
      if i.val = 0 then (d ≤ j.val ∧ j.val < q) ∨
        ∃ h : Fin d, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = q+h.val)
      else j.val < q)
  ∀ F : Finset T,
    let live := fun (x : M) => F.filter (fun t => ∀ i, t i ∈ x i)
    let rank := fun (t : T) => (t 0).val+N*((t 1).val+N*(t 2).val)
    let z := fun (x : M) => (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]
    let b := 3*N+2
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
      C.output < b+C.size ∧ C.size ≤ 48*(F.card+N+1) ∧
      ∃ tap : Fin 3 → Fin N → Fin (b+C.size),
        let rep := fun (x : M) (i : Fin 3) (j : Fin N) =>
          (C.wires (z x)).getD (tap i j).val false = true
        (∀ x, (C.eval (z x) = true ↔ (live x).Nonempty) ∧ ∀ i j, rep x i j ↔
          ((∃ X, x = pin X) ∧ j ∈ x i) ∨
          ((¬∃ X, x = pin X) ∧ ∃ t ∈ live x, t i = j ∧ ∀ u ∈ live x, rank t ≤ rank u)) ∧
        ∀ w : Nat, 0 < w →
          ((∀ x, ∃ W : Finset T, W ⊆ live x ∧ W.card ≤ w ∧
            (W.Nonempty ↔ (live x).Nonempty) ∧ ∀ i j, rep x i j ↔ ∃ t ∈ W, t i = j) ↔
          ∀ X : Fin d → Bool, ∃ W : Finset T, W ⊆ live (pin X) ∧ W.card ≤ w ∧
            ∀ i j, j ∈ pin X i ↔ ∃ t ∈ W, t i = j) := by
  intro q d hq hdq N T M pin F live rank z b
  have hinj : ∀ t u : T, rank t = rank u → t = u :=
    fun t u h => PEqualNP.Outside.L_meta_61169.rank_inj t u h
  let r : T → T → Prop := fun t u => rank t ≤ rank u
  haveI : DecidableRel r := fun t u => Nat.decLe _ _
  haveI : IsTrans T r := ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  haveI : Std.Antisymm r := ⟨fun a b h1 h2 => hinj a b (le_antisymm h1 h2)⟩
  haveI : Std.Total r := ⟨fun a b => le_total _ _⟩
  let l := F.sort r
  have hlen : l.length = F.card := Finset.length_sort r
  have hmem : ∀ t, t ∈ l ↔ t ∈ F := fun t => Finset.mem_sort r
  have hpw : l.Pairwise (fun a b => rank a < rank b) :=
    ((Finset.pairwise_sort F r).and (Finset.sort_nodup F r)).imp
      (fun h => lt_of_le_of_ne h.1 (fun e => h.2 (hinj _ _ e)))
  obtain ⟨S, hC, hev, hrep⟩ := PEqualNP.Outside.L_meta_61169.build (q := q) (d := d) l
  obtain ⟨C, hF, hR, hsz, hS⟩ := hC
  obtain ⟨wo, hwo, ewo⟩ := hS _ hev
  choose tw htw etw using fun i j => hS _ (hrep i j)
  have hlv : ∀ (t : T) (x : M), PEqualNP.Outside.L_meta_61169.lv t x = true ↔ ∀ i, t i ∈ x i :=
    PEqualNP.Outside.L_meta_61169.lv_iff
  have hlive : ∀ (x : M) (t : T), t ∈ live x ↔ t ∈ l ∧ PEqualNP.Outside.L_meta_61169.lv t x = true := by
    intro x t
    rw [hlv, hmem]
    exact Finset.mem_filter
  refine ⟨⟨C.gates, wo⟩, hF, hR, hwo, ?_, fun i j => ⟨tw i j, htw i j⟩, ?_⟩
  · have : C.gates.length ≤ 24*(q+d) + 8*l.length + 1 := hsz
    rw [hlen] at this
    show C.gates.length ≤ 48*(F.card+(q+d)+1)
    omega
  · intro rep
    have hsel : ∀ x i j, PEqualNP.Outside.L_meta_61169.sel l i j x = true ↔
        ∃ t ∈ live x, t i = j ∧ ∀ u ∈ live x, rank t ≤ rank u := by
      intro x i j
      rw [PEqualNP.Outside.L_meta_61169.sel, PEqualNP.Outside.L_meta_61169.scanA_iff rank l hpw]
      simp only [Bool.false_eq_true, false_or, true_and, hlive]
      constructor
      · rintro ⟨t, ht, h1, h2, h3⟩
        exact ⟨t, ⟨ht, h2⟩, h1, fun u hu => h3 u hu.1 hu.2⟩
      · rintro ⟨t, ⟨ht, h2⟩, h1, h3⟩
        exact ⟨t, ht, h1, h2, fun u hu hu' => h3 u ⟨hu, hu'⟩⟩
    have hrepI : ∀ x i j, rep x i j ↔ ((∃ X, x = pin X) ∧ j ∈ x i) ∨
        ((¬∃ X, x = pin X) ∧ ∃ t ∈ live x, t i = j ∧ ∀ u ∈ live x, rank t ≤ rank u) := by
      intro x i j
      have e : rep x i j ↔ PEqualNP.Outside.L_meta_61169.repS q d l (i, j) x = true := by
        rw [← etw i j x]; exact Iff.rfl
      rw [e]
      have hp := PEqualNP.Outside.L_meta_61169.pinS_iff hdq x
      have hpin : (∃ X, x = pin X) ↔ PEqualNP.Outside.L_meta_61169.pinS q d x = true := hp.symm
      rw [hpin, ← hsel]
      simp only [PEqualNP.Outside.L_meta_61169.repS, PEqualNP.Outside.L_meta_61169.bit]
      cases PEqualNP.Outside.L_meta_61169.pinS q d x <;> simp
    refine ⟨fun x => ⟨?_, hrepI x⟩, fun w hw => ?_⟩
    · have e : (Circuit.eval ⟨C.gates, wo⟩ (z x) = true) ↔
          PEqualNP.Outside.L_meta_61169.scanP (fun _ => false) l x = true := by
        rw [← ewo x]; exact Iff.rfl
      rw [e, PEqualNP.Outside.L_meta_61169.scanP_iff]
      simp only [Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨t, ht, h⟩; exact ⟨t, (hlive x t).2 ⟨ht, h⟩⟩
      · rintro ⟨t, ht⟩; exact ⟨t, ((hlive x t).1 ht).1, ((hlive x t).1 ht).2⟩
    · exact PEqualNP.Outside.L_meta_61169.width_logic pin live rank hinj
        (fun X => ⟨⟨0, by omega⟩, by simp [pin, hq]⟩) rep hrepI w hw

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2270

namespace GateBridgeN

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

variable {α : Type*}

def Scheduled (n : Nat) (F : α → (Fin n → Bool) → Bool) (k nc : Nat) (S : Set α) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ notCount ⟨gs, 0⟩ = nc ∧ ReadsBack n ⟨gs, 0⟩ ∧ FanInTwo ⟨gs, 0⟩ ∧
    ∀ a ∈ S, ∃ i : Nat, i < n + k ∧
      ∀ x : Fin n → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = F a x

theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem start {n : Nat} {F : α → (Fin n → Bool) → Bool}
    (input : Fin n → α) (h : ∀ i x, F (input i) x = x i) :
    Scheduled n F 0 0 (Set.range input) := by
  refine ⟨[], rfl, rfl, ?_, ?_, ?_⟩
  · simp [ReadsBack]
  · simp [FanInTwo]
  · intro a ha
    obtain ⟨i, rfl⟩ := Set.mem_range.mp ha
    refine ⟨i.val, by simp, fun x => ?_⟩
    change (List.ofFn x).getD i.val false = F (input i) x
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, h i x]

theorem restrict {n k nc : Nat} {F : α → (Fin n → Bool) → Bool} {S T : Set α}
    (h : Scheduled n F k nc S) (hsub : T ⊆ S) : Scheduled n F k nc T := by
  obtain ⟨gs, hs, hnc, hr, hf, hw⟩ := h
  exact ⟨gs, hs, hnc, hr, hf, fun a ha => hw a (hsub ha)⟩

theorem realizeDeps {n k : Nat} {F : α → (Fin n → Bool) → Bool} {S : Set α}
    {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : Nat, i < n + k ∧
      ∀ x : Fin n → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = F a x)
    (deps : List α) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List Nat, is.length = deps.length ∧ (∀ i ∈ is, i < n + k) ∧
      ∀ x : Fin n → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false) =
          deps.map (fun a => F a x) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun x => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval x, hvals x]

def isNotGate : GateOp → Nat
  | .not => 1
  | _ => 0

theorem push {n k nc : Nat} {F : α → (Fin n → Bool) → Bool} {S : Set α}
    (h : Scheduled n F k nc S) (op : GateOp) (deps : List α) (out : α)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ x, F out x = op.eval (deps.map fun a => F a x)) :
    Scheduled n F (k + 1) (nc + isNotGate op) (insert out S) := by
  obtain ⟨gs, hgs, hnc, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (x : Fin n → Bool) :
      ((Circuit.mk gs 0).wires (List.ofFn x)).length = n + k := by
    rw [wireLength]
    simpa using congrArg (n + ·) hgs
  have hsnoc (x : Fin n → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (List.ofFn x) =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [F out x] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (List.ofFn x) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false)] =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [F out x]
    rw [hvalues x, hval x]
  have hnc_new : notCount ⟨gs ++ [g], 0⟩ = nc + isNotGate op := by
    dsimp only [notCount] at hnc ⊢
    rw [List.filter_append, List.length_append, hnc, List.filter_cons, List.filter_nil]
    cases op <;> rfl
  refine ⟨gs ++ [g], by simp [hgs], hnc_new, ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases hj' : j < gs.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact hr j hj' i hi
    · have heq : j = gs.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    change g' ∈ gs ++ [g] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · have heq : g' = g := List.mem_singleton.mp hg'
      subst g'
      refine ⟨hop, ?_⟩
      change is.length ≤ 2
      simpa only [his] using hlen
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨n + k, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append_right _ _ _ _ (by simp [hlength x])]
      simp [hlength x]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append _ _ _ _ (by simpa [hlength x] using hi), hval' x]

end GateBridgeN

namespace Build068

open PEqualNP.CircuitLowerBounds

variable {n : Nat}
abbrev Sig (n : Nat) := (Fin n → Bool) → Bool

def BuildN (A B : Set (Sig n)) (b nb : Nat) : Prop :=
  True ∧ (∀ {m mn S}, GateBridgeN.Scheduled n id m mn S → A ⊆ S →
    ∃ c ≤ b, ∃ cn ≤ nb, GateBridgeN.Scheduled n id (m + c) (mn + cn) (S ∪ B))

theorem BuildN.run {A B : Set (Sig n)} {b nb m mn S} (H : BuildN A B b nb)
    (HS : GateBridgeN.Scheduled n id m mn S) (hA : A ⊆ S) :
    ∃ c ≤ b, ∃ cn ≤ nb, GateBridgeN.Scheduled n id (m + c) (mn + cn) (S ∪ B) := H.2 HS hA

theorem idle {A B : Set (Sig n)} (h : B ⊆ A) : BuildN A B 0 0 := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hA
  refine ⟨0, Nat.le_refl _, 0, Nat.le_refl _, ?_⟩
  simpa [Set.union_eq_left.mpr (h.trans hA)] using HS

theorem relax {A B C D : Set (Sig n)} {b d nb nd : Nat}
    (H : BuildN A B b nb) (hA : A ⊆ C) (hB : D ⊆ B) (h : b ≤ d) (hn : nb ≤ nd) : BuildN C D d nd := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hC
  obtain ⟨c, hc, cn, hcn, HS'⟩ := H.run HS (hA.trans hC)
  exact ⟨c, hc.trans h, cn, hcn.trans hn, GateBridgeN.restrict HS' (Set.union_subset_union le_rfl hB)⟩

theorem seq {A B C : Set (Sig n)} {b c nb nc : Nat}
    (H : BuildN A B b nb) (J : BuildN (A ∪ B) C c nc) : BuildN A (B ∪ C) (b + c) (nb + nc) := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hA
  obtain ⟨d, hd, dn, hdn, K⟩ := H.run HS hA
  obtain ⟨e, he, en, hen, K'⟩ := J.run K (Set.union_subset_union hA le_rfl)
  exact ⟨d + e, Nat.add_le_add hd he, dn + en, Nat.add_le_add hdn hen,
    by simpa [Nat.add_assoc, Set.union_assoc] using K'⟩

theorem one {A : Set (Sig n)} (op : GateOp) (deps : List (Sig n))
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : deps.length ≤ 2)
    (hd : ∀ g ∈ deps, g ∈ A) (f : Sig n)
    (hv : ∀ x, f x = op.eval (deps.map fun g => g x)) :
    BuildN A {f} 1 (GateBridgeN.isNotGate op) := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hA
  refine ⟨1, le_rfl, GateBridgeN.isNotGate op, le_rfl, ?_⟩
  have h := GateBridgeN.push HS op deps f hop hlen (fun g hg => hA (hd g hg)) hv
  rw [Set.insert_eq] at h
  exact GateBridgeN.restrict h (by intro g hg; exact hg.elim Or.inr Or.inl)

def ban (f g : Sig n) : Sig n := fun x => f x && g x
def bor (f g : Sig n) : Sig n := fun x => f x || g x
def bnt (f : Sig n) : Sig n := fun x => !f x

theorem andG {A : Set (Sig n)} {f g : Sig n} (hf : f ∈ A) (hg : g ∈ A) :
    BuildN A {ban f g} 1 0 :=
  one .and [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (ban f g) (by simp [GateOp.eval, ban])

theorem orG {A : Set (Sig n)} {f g : Sig n} (hf : f ∈ A) (hg : g ∈ A) :
    BuildN A {bor f g} 1 0 :=
  one .or [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (bor f g) (by simp [GateOp.eval, bor])

theorem notG {A : Set (Sig n)} {f : Sig n} (hf : f ∈ A) : BuildN A {bnt f} 1 1 :=
  one .not [f] (by simp) (by simp) (by simpa using hf) (bnt f) (by simp [GateOp.eval, bnt])

theorem constG {A : Set (Sig n)} (b : Bool) : BuildN A {fun _ => b} 1 0 := by
  cases b
  · exact one .or [] (by simp) (by simp) (by simp) (fun _ => false) (by intro; rfl)
  · exact one .and [] (by simp) (by simp) (by simp) (fun _ => true) (by intro; rfl)
theorem listBuild {α : Type*} {A : Set (Sig n)} (xs : List α)
    (F : α → Sig n) (c cn : Nat) (H : ∀ a ∈ xs, BuildN A {F a} c cn) :
    BuildN A {f | ∃ a ∈ xs, f = F a} (xs.length * c) (xs.length * cn) := by
  induction xs with
  | nil =>
    exact relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by simp) (by simp) (by simp)
  | cons a xs ih =>
    have h1 := H a List.mem_cons_self
    have h2 := ih (fun b hb => H b (List.mem_cons_of_mem a hb))
    have h2' := relax h2 (C := A ∪ {F a}) Set.subset_union_left le_rfl le_rfl le_rfl
    refine relax (seq h1 h2') le_rfl ?_ ?_ ?_
    · rintro f ⟨b, hb, rfl⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]

theorem finG {k : Nat} {A : Set (Sig n)} (F : Fin k → Sig n) (c cn : Nat)
    (H : ∀ i, BuildN A {F i} c cn) : BuildN A (Set.range F) (k * c) (k * cn) := by
  have h := listBuild (List.finRange k) F c cn (fun i _ => H i)
  rw [List.length_finRange] at h
  refine relax h le_rfl ?_ le_rfl le_rfl
  rintro _ ⟨i, rfl⟩
  exact ⟨i, List.mem_finRange i, rfl⟩
end Build068

namespace Construct

open Build068 PEqualNP.CircuitLowerBounds

variable {n : Nat}

theorem step2 {A : Set (Sig n)} {f g h : Sig n} (hf : f ∈ A) (hg : g ∈ A) (hh : h ∈ A) :
    BuildN A {bor h (ban f g)} 2 0 := by
  have h1 := andG hf hg
  have h2 := orG (A := A ∪ {ban f g}) (Or.inl hh) (Or.inr rfl)
  exact relax (seq h1 h2) le_rfl (by intro z hz; exact Or.inr hz) le_rfl le_rfl

theorem rangeBuild {A : Set (Sig n)} (k : Nat) (F : Nat → Sig n) (c cn : Nat)
    (H : ∀ i < k, BuildN A {F i} c cn) :
    BuildN A {f | ∃ i < k, f = F i} (k * c) (k * cn) := by
  have h := listBuild (List.range k) F c cn (fun i hi => H i (List.mem_range.mp hi))
  rw [List.length_range] at h
  refine relax h le_rfl ?_ le_rfl le_rfl
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, List.mem_range.mpr hi, rfl⟩

def T : Nat → Nat
  | 0 => 0
  | r + 1 => T r + 4 * 2 ^ r - 3

theorem T_add (r : Nat) : T r + 3 * r = 4 * (2 ^ r - 1) := by
  induction r with
  | zero => simp [T]
  | succ r ih =>
    simp only [T]
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [pow_succ]
    omega

def Srt (L : Nat) (u : Nat → Sig n) (x : Fin n → Bool) : Prop :=
  ∀ i j, i ≤ j → j < L → u i x = true → u j x = true

theorem inverter : ∀ (r : Nat) (A : Set (Sig n)) (u : Nat → Sig n),
    (∀ i < 2 ^ r - 1, u i ∈ A) →
    ∃ nu : Nat → Sig n, BuildN A {f | ∃ i < 2 ^ r - 1, f = nu i} (T r) r ∧
      ∀ x, Srt (2 ^ r - 1) u x → ∀ i < 2 ^ r - 1, nu i x = !(u i x) := by
  intro r
  induction r with
  | zero =>
    intro A u _
    refine ⟨u, relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by
      rintro f ⟨i, hi, _⟩; simp at hi) le_rfl le_rfl, ?_⟩
    intro x _ i hi; simp at hi
  | succ r ih =>
    intro A u hu
    set k := 2 ^ r - 1 with hk
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hlen : 2 ^ (r + 1) - 1 = 2 * k + 1 := by rw [pow_succ]; omega
    rw [hlen] at hu ⊢
    let nm : Sig n := bnt (u k)
    have H1 : BuildN A {nm} 1 1 := notG (hu k (by omega))
    let A1 := A ∪ {nm}
    let fd : Nat → Sig n := fun i => bor (u i) (ban (u (k + 1 + i)) nm)
    have H2 : BuildN A1 {f | ∃ i < k, f = fd i} (k * 2) (k * 0) :=
      rangeBuild k fd 2 0 (fun i hi => step2 (Or.inl (hu _ (by omega))) (Or.inr rfl)
        (Or.inl (hu _ (by omega))))
    let A2 := A1 ∪ {f | ∃ i < k, f = fd i}
    obtain ⟨nf, H3, hnf⟩ := ih A2 fd (fun i hi => Or.inr ⟨i, hi, rfl⟩)
    let A3 := A2 ∪ {f | ∃ i < k, f = nf i}
    let nu : Nat → Sig n := fun i =>
      if i < k then bor (nf i) nm else if i = k then nm else ban (nf (i - k - 1)) nm
    have H4 : BuildN A3 {f | ∃ i < k, f = bor (nf i) nm} (k * 1) (k * 0) :=
      rangeBuild k _ 1 0 (fun i hi => orG (Or.inr ⟨i, hi, rfl⟩) (Or.inl (Or.inl (Or.inr rfl))))
    have H5 : BuildN A3 {f | ∃ i < k, f = ban (nf i) nm} (k * 1) (k * 0) :=
      rangeBuild k _ 1 0 (fun i hi => andG (Or.inr ⟨i, hi, rfl⟩) (Or.inl (Or.inl (Or.inr rfl))))
    have H45 := seq H4 (relax H5 (C := A3 ∪ {f | ∃ i < k, f = bor (nf i) nm})
      Set.subset_union_left le_rfl le_rfl le_rfl)
    have Hall := seq (seq (seq H1 H2) (relax H3 (C := A ∪ ({nm} ∪ {f | ∃ i < k, f = fd i}))
      (fun z hz => by simp only [A1, A2, Set.mem_union] at hz ⊢; tauto) le_rfl le_rfl le_rfl))
      (relax H45 (C := A ∪ ({nm} ∪ {f | ∃ i < k, f = fd i} ∪ {f | ∃ i < k, f = nf i}))
      (fun z hz => by simp only [A1, A2, A3, Set.mem_union] at hz ⊢; tauto) le_rfl le_rfl le_rfl)
    refine ⟨nu, relax Hall le_rfl ?_ ?_ ?_, ?_⟩
    · rintro f ⟨i, hi, rfl⟩
      simp only [nu]
      split_ifs with h1 h2
      · exact Or.inr (Or.inl ⟨i, h1, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr ⟨i - k - 1, by omega, rfl⟩)
    · simp only [T]; omega
    · omega
    · intro x hs i hi
      have hsk : ∀ j, j < 2 * k + 1 → k ≤ j → u k x = true → u j x = true :=
        fun j hj hkj h => hs k j hkj hj h
      cases hmid : u k x
      ·
        have hlow : ∀ j < k, u j x = false := by
          intro j hj
          cases hj' : u j x
          · rfl
          · have := hs j k (by omega) (by omega) hj'; rw [hmid] at this; exact this.symm
        have hnmx : nm x = true := by simp [nm, bnt, hmid]
        have hfd : ∀ j < k, fd j x = u (k + 1 + j) x := by
          intro j hj; simp [fd, bor, ban, hnmx, hlow j hj]
        have hsrt : Srt k fd x := by
          intro a b hab hb ha
          rw [hfd a (by omega)] at ha; rw [hfd b hb]
          exact hs _ _ (by omega) (by omega) ha
        have hnf' := hnf x hsrt
        simp only [nu]
        split_ifs with h1 h2
        · simp [bor, hnmx, hlow i h1]
        · subst h2; simp [nm, bnt]
        · simp only [ban, hnmx, Bool.and_true]
          rw [hnf' _ (by omega), hfd _ (by omega)]
          congr 3; omega
      · have hnmx : nm x = false := by simp [nm, bnt, hmid]
        have hfd : ∀ j < k, fd j x = u j x := by
          intro j hj; simp [fd, bor, ban, hnmx]
        have hsrt : Srt k fd x := by
          intro a b hab hb ha
          rw [hfd a (by omega)] at ha; rw [hfd b hb]
          exact hs _ _ hab (by omega) ha
        have hnf' := hnf x hsrt
        simp only [nu]
        split_ifs with h1 h2
        · simp only [bor, hnmx, Bool.or_false]; rw [hnf' i h1, hfd i h1]
        · subst h2; simp [nm, bnt]
        · simp only [ban, hnmx, Bool.and_false]
          rw [hsk i hi (by omega) hmid]; rfl

end Construct

theorem flat_len (n : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n → Bool),
    (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.length = k * n := by
  intro k
  induction k with
  | zero => intro f; simp
  | succ k ih =>
    intro f
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, ih]
    ring

theorem flat_get (n : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n → Bool) (i : Fin k) (j : Fin n),
    (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.getD (i.val * n + j.val) false = f i j := by
  intro k
  induction k with
  | zero => intro f i; exact i.elim0
  | succ k ih =>
    intro f i j
    rw [List.ofFn_succ, List.flatten_cons]
    induction i using Fin.cases with
    | zero =>
      rw [List.getD_append _ _ _ _ (by simp)]
      simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by
        rw [List.length_ofFn, Fin.val_succ]
        nlinarith)]
      have e : (i.succ.val * n + j.val) - (List.ofFn (fun j => f 0 j)).length = i.val * n + j.val := by
        rw [List.length_ofFn, Fin.val_succ, Nat.add_mul, Nat.one_mul]
        omega
      rw [e]
      exact ih (fun i j => f i.succ j) i j

def inp (k n : ℕ) (x : Fin k → Finset (Fin n)) : List Bool :=
  (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false, true]

theorem inp_len (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).length = k * n + 2 := by
  rw [inp, List.length_append, flat_len]
  rfl

theorem idx_lt {k n : ℕ} (i : Fin k) (j : Fin n) : i.val * n + j.val < k * n := by
  have h1 : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n i.2
  have h2 := j.2
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem inp_lab (k n : ℕ) (x : Fin k → Finset (Fin n)) (i : Fin k) (j : Fin n) :
    (inp k n x).getD (i.val * n + j.val) false = decide (j ∈ x i) := by
  rw [inp, List.getD_append _ _ _ _ (by rw [flat_len]; exact idx_lt i j)]
  exact flat_get n k (fun i j => decide (j ∈ x i)) i j



theorem firstTerm (a b j : Nat) :
    a^(j+1) + (j+1)*b*a^j ≤ (a+b)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ (a^(j+1) + (j+1)*b*a^j)*(a+b) := by rw [pow_succ a (j+1), pow_succ a j]; ring_nf; omega
      _ ≤ (a+b)^(j+1)*(a+b) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

theorem decay {t w d : Nat} (ht : 0 < t) (hd : 0 < d) (hw : t < d*w) :
    2*t^d < (t+w)^d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h := Nat.mul_lt_mul_of_pos_right hw (pow_pos ht j)
  have h' := firstTerm t w j
  rw [pow_succ t j] at h' ⊢
  simp only [Nat.succ_eq_add_one] at h ⊢
  nlinarith only [h,h']

theorem sample {D M : Type} [Fintype D] [Fintype M] [DecidableEq D]
    (box : M → Finset D) (q l w : Nat) (hq : 0 < q) (hl : 0 < l) (hw : 0 < w)
    (hm : Fintype.card M ≤ 2^l) (hd : Fintype.card D ≤ q*w) :
    ∃ H : Finset D, H.card ≤ l*q ∧ ∀ x, Disjoint H (box x) → (box x).card ≤ w := by
  classical
  let N := Fintype.card D
  by_cases small : N ≤ w
  · exact ⟨∅,by simp,fun x _ => (Finset.card_le_univ _).trans small⟩
  have cut := decay (t := N-w) (w := w) (d := q) (by omega) hq (by change N ≤ q*w at hd; omega)
  rw [Nat.sub_add_cancel (by omega)] at cut
  have bound : 2^l * (N-w)^(l*q) < N^(l*q) := by
    have h := Nat.pow_lt_pow_left cut (by omega : l ≠ 0)
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm q l] at h
    exact h
  let big := Finset.univ.filter (fun x : M => w < (box x).card)
  let bad := fun x : M => Fintype.piFinset (fun _ : Fin (l*q) => (box x)ᶜ)
  have few : (big.biUnion bad).card < Fintype.card (Fin (l*q) → D) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    apply lt_of_le_of_lt Finset.card_biUnion_le
    calc
      ∑ x ∈ big, (bad x).card ≤ ∑ _x ∈ big, (N-w)^(l*q) := by
        apply Finset.sum_le_sum
        intro x hx
        have hb := (Finset.mem_filter.mp hx).2
        simp only [bad,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
          Finset.card_compl]
        exact Nat.pow_le_pow_left (Nat.sub_le_sub_left hb.le _) _
      _ ≤ 2^l * (N-w)^(l*q) := by
        simpa using Nat.mul_le_mul_right ((N-w)^(l*q)) ((Finset.card_le_univ big).trans hm)
      _ < _ := bound
  obtain ⟨f,hf⟩ : ∃ f, f ∉ big.biUnion bad := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h,Finset.card_univ] at few
    omega
  refine ⟨Finset.univ.image f,by simpa using (Finset.card_image_le (s := Finset.univ) (f := f)),?_⟩
  intro x hx
  by_contra! h
  apply hf (Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩)
  apply Fintype.mem_piFinset.mpr
  intro i
  exact Finset.mem_compl.mpr (fun hi => Finset.disjoint_left.mp hx (Finset.mem_image_of_mem f (Finset.mem_univ i)) hi)

theorem layers {D M : Type} [Fintype D] [Fintype M] [DecidableEq D]
    (box : M → Finset D) (l d : Nat) (hl : 0 < l) (hd : 0 < d) (hm : Fintype.card M ≤ 2^l)
    (j : Nat) (F : Finset D) (hF : F.card ≤ l*d^(j+1)) :
    ∃ c : D → Nat, (∀ a ∈ F, c a ≤ j) ∧ ∀ x i, (∀ a ∈ F ∩ box x, i ≤ c a) →
      ((F ∩ box x).filter (fun a => c a = i)).card ≤ l*d := by
  classical
  induction j generalizing F with
  | zero =>
    exact ⟨fun _ => 0,by simp,fun x i _ => (Finset.card_filter_le _ _).trans
      ((Finset.card_le_card Finset.inter_subset_left).trans (by simpa using hF))⟩
  | succ j ih =>
    let sub := fun x => (F ∩ box x).subtype (· ∈ F)
    have val (x : M) : (sub x).map (Function.Embedding.subtype _) = F ∩ box x := by
      ext a
      simp [sub]
      exact fun h _ => h
    obtain ⟨H,hH,hit⟩ := sample sub (d^(j+1)) l (l*d) (pow_pos hd _) hl (Nat.mul_pos hl hd) hm
      (by simpa [pow_succ d (j+1),Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hF)
    let G := H.map (Function.Embedding.subtype _)
    have hGF : G ⊆ F := by
      intro a ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
      exact b.property
    obtain ⟨c,hc,hsmall⟩ := ih G (by simpa [G] using hH)
    let e := fun a => if a ∈ G then c a else j+1
    refine ⟨e,fun a _ => by dsimp [e]; split_ifs with h; exacts [(hc _ h).trans (by omega),le_rfl],?_⟩
    intro x i hmin
    by_cases hi : i ≤ j
    · apply le_trans _ (hsmall x i (fun a ha => by
        obtain ⟨hg,hb⟩ := Finset.mem_inter.mp ha
        simpa [e,hg] using hmin a (Finset.mem_inter.mpr ⟨hGF hg,hb⟩)))
      apply Finset.card_le_card
      intro a ha
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp ha
      have hg : a ∈ G := by by_contra hh; simp [e,hh] at he; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hg,(Finset.mem_inter.mp hx).2⟩,by simpa [e,hg] using he⟩
    · have dis : Disjoint H (sub x) := by
        apply Finset.disjoint_left.mpr
        intro a ha hb
        have hg : a.val ∈ G := Finset.mem_map.mpr ⟨a,ha,rfl⟩
        have hx : a.val ∈ F ∩ box x := val x ▸ Finset.mem_map.mpr ⟨a,hb,rfl⟩
        have low := hmin a.val hx
        simp [e,hg] at low
        have := hc _ hg
        omega
      apply (Finset.card_filter_le _ _).trans
      rw [← val,Finset.card_map]
      exact hit x dis

open Build068 Construct PEqualNP.CircuitLowerBounds

theorem family {n : Nat} {I : Type} {A : Set (Sig n)} (F : Finset I)
    (f : I → Sig n) (cost : I → Nat) (h : ∀ i ∈ F, BuildN A {f i} (cost i) 0) :
    BuildN A {g | ∃ i ∈ F, g = f i} (F.sum cost) 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by simp) (by simp) le_rfl
  | @insert i F hi ih =>
    have h1 := h i (by simp)
    have h2 := ih (fun j hj => h j (by simp [hj]))
    apply relax (seq h1 (relax h2 (C := A ∪ {f i}) Set.subset_union_left le_rfl le_rfl le_rfl)) le_rfl
    · rintro _ ⟨j,hj,rfl⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl rfl
      · exact Or.inr ⟨j,hj,rfl⟩
    · simp [hi]
    · rfl

theorem aggregate {n : Nat} {I : Type} {A : Set (Sig n)} (F : Finset I)
    (f : I → Sig n) (h : ∀ i ∈ F, f i ∈ A) (all : Bool) :
    ∃ g : Sig n, BuildN A {g} (F.card+1) 0 ∧ ∀ z, g z = true ↔
      if all then ∀ i ∈ F, f i z = true else ∃ i ∈ F, f i z = true := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => all,by simpa using constG (A := A) all,?_⟩
    cases all <;> simp
  | @insert i F hi ih =>
    obtain ⟨g,bg,vg⟩ := ih (fun j hj => h j (by simp [hj]))
    have h1 : f i ∈ A ∪ {g} := Or.inl (h i (by simp))
    have h2 : g ∈ A ∪ {g} := Or.inr rfl
    cases all
    · refine ⟨bor (f i) g,relax (seq bg (orG h1 h2)) le_rfl Set.subset_union_right (by simp [hi]) le_rfl,?_⟩
      intro z
      simp [bor,vg]
    · refine ⟨ban (f i) g,relax (seq bg (andG h1 h2)) le_rfl Set.subset_union_right (by simp [hi]) le_rfl,?_⟩
      intro z
      simp [ban,vg]

theorem selector {n r m nc : Nat} {D : Type} [Fintype D] [DecidableEq D]
    (A : Set (Sig n)) (base : GateBridgeN.Scheduled n id m nc A)
    (p : D → Sig n) (hp : ∀ a, p a ∈ A) (c : D → Nat) (hc : ∀ a, c a < 2^r) :
    ∃ (C : Circuit) (tap : D → Fin (n+C.size)),
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧
      C.output < n+C.size ∧ PEqualNP.NotBracket.notCount C ≤ nc+r ∧
      C.size ≤ m + 2*Fintype.card D + (2^r+1)^2 + 6*2^r ∧
      ∀ z, (C.eval (List.ofFn z) = true ↔ ∃ a, p a z = true) ∧
        ∀ a, (C.wires (List.ofFn z)).getD (tap a).val false = true ↔
          p a z = true ∧ ∀ b, p b z = true → c a ≤ c b := by
  classical
  let L := 2^r
  have pos : 0 < L := pow_pos (by decide) _
  let I := Finset.range L
  let F := fun i => Finset.univ.filter (fun a => c a = i)
  choose g bg vg using fun i => aggregate (A := A) (F i) p (fun a _ => hp a) false
  have B := family I g (fun i => (F i).card+1) (fun i _ => bg i)
  have hsum : (∑ i ∈ I, ((F i).card+1)) = Fintype.card D + L := by
    rw [Finset.sum_add_distrib]
    have he := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset D)) (t := I)
      (f := c) (fun a _ => Finset.mem_range.mpr (hc a))
    simp [I,F,← he]
  obtain ⟨m1,hm1,n1,hn1,H1⟩ := B.run base le_rfl
  rw [hsum] at hm1
  choose u bu vu using fun i => aggregate (A := A ∪ {g' | ∃ i ∈ I, g' = g i})
    (Finset.range (i+1) ∩ I) g (fun j hj => Or.inr ⟨j,(Finset.mem_inter.mp hj).2,rfl⟩) false
  have ev (i : Nat) (z) : u i z = true ↔ ∃ a, p a z = true ∧ c a ≤ i := by
    simp only [vu,vg,Bool.false_eq_true,ite_false,F,I,Finset.mem_inter,Finset.mem_range,
      Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,⟨hj,_⟩,a,rfl,ha⟩
      exact ⟨a,ha,by omega⟩
    · rintro ⟨a,ha,hc'⟩
      exact ⟨c a,⟨by omega,hc a⟩,a,rfl,ha⟩
  have U := family I u (fun _ => L+1) (fun i _ =>
    relax (bu i) le_rfl le_rfl (by simp [I]) le_rfl)
  obtain ⟨m2,hm2,n2,hn2,H2⟩ := U.run H1 le_rfl
  simp [I] at hm2
  obtain ⟨nu,BN,vn⟩ := inverter r ((A ∪ {g' | ∃ i ∈ I, g' = g i}) ∪ {g' | ∃ i ∈ I, g' = u i}) u
    (fun i hi => Or.inr ⟨i,Finset.mem_range.mpr (by change i < L-1 at hi; omega),rfl⟩)
  obtain ⟨m3,hm3,n3,hn3,H3⟩ := BN.run H2 le_rfl
  let v := fun a => if c a = 0 then p a else ban (p a) (nu (c a-1))
  let A3 := ((A ∪ {g' | ∃ i ∈ I, g' = g i}) ∪
    {g' | ∃ i ∈ I, g' = u i}) ∪ {g' | ∃ i < 2^r-1, g' = nu i}
  have HB := family Finset.univ v (fun _ => 1) (A := A3) (fun a _ => by
      have hpa : p a ∈ A3 := Or.inl (Or.inl (Or.inl (hp a)))
      dsimp only [v]
      split_ifs with h
      · exact relax (idle (Set.singleton_subset_iff.mpr hpa)) le_rfl le_rfl (by decide) le_rfl
      · exact andG hpa (Or.inr ⟨_,by have := hc a; omega,rfl⟩))
  obtain ⟨m4,hm4,n4,hn4,gs,hgs,hnc,hr,hf,hw⟩ := HB.run H3 le_rfl
  simp at hm4
  obtain ⟨o,ho,vo⟩ := hw (u (L-1)) (Or.inl (Or.inl (Or.inr ⟨_,Finset.mem_range.mpr (by omega),rfl⟩)))
  choose t ht vt using fun a => hw (v a) (Or.inr ⟨a,Finset.mem_univ _,rfl⟩)
  refine ⟨⟨gs,o⟩,fun a => ⟨t a,by simpa [Circuit.size,hgs] using ht a⟩,hf,hr,
    by simpa [Circuit.size,hgs] using ho,?_,?_,?_⟩
  · change PEqualNP.NotBracket.notCount ⟨gs,0⟩ ≤ _
    omega
  · simp only [Circuit.size,hgs]
    have h := T_add r
    change m3 ≤ T r at hm3
    change m2 ≤ L * (L+1) at hm2
    change T r + 3*r = 4*(L-1) at h
    change _ ≤ m + 2*Fintype.card D + (L+1)^2 + 6*L
    nlinarith only [hm1,hm2,hm3,hm4,h,Nat.sub_le L 1]
  · intro z
    constructor
    · change ((Circuit.mk gs 0).wires (List.ofFn z)).getD o false = true ↔ _
      rw [vo]
      change u (L-1) z = true ↔ _
      rw [ev]
      exact ⟨fun ⟨a,h,_⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,h,by have := hc a; change c a < L at this; omega⟩⟩
    · intro a
      change ((Circuit.mk gs 0).wires (List.ofFn z)).getD (t a) false = true ↔ _
      rw [vt]
      change v a z = true ↔ _
      by_cases h : c a = 0
      · simp [v,h]
      have hs : Srt (2^r-1) u z := fun i j hij _ hi => by
        obtain ⟨a,ha,hai⟩ := (ev i z).mp hi
        exact (ev j z).mpr ⟨a,ha,hai.trans hij⟩
      simp only [v,ite_false, h,ban,Bool.and_eq_true,vn z hs (c a-1) (by have := hc a; omega),
        Bool.not_eq_true']
      have eqv : u (c a-1) z = false ↔ ¬ u (c a-1) z = true := by cases u (c a-1) z <;> simp
      rw [eqv,ev]
      constructor
      · rintro ⟨hp',hh⟩
        exact ⟨hp',fun b hb => by by_contra! he; exact hh ⟨b,hb,by omega⟩⟩
      · rintro ⟨hp',hh⟩
        exact ⟨hp',fun ⟨b,hb,hb'⟩ => by have := hh b hb; omega⟩

end PEqualNP.Outside.L_lib_2270

open PEqualNP.Outside.L_lib_2270 PEqualNP.Outside.L_lib_2270.Build068

theorem PEqualNP.Outside.L_lib_2270 : (∀ (k n r : Nat), 2 ≤ k → 0 < n →
  let D := Fin k → Fin n
  let M := Fin k → Finset (Fin n)
  let b := k*n+2
  let L := 2^r
  let works := fun (w : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
    C.output < b+C.size ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
    ∃ tap : D → Fin (b+C.size), ∀ x : M,
      let wires := (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]
      let live := Finset.univ.filter (fun a : D => ∀ i, a i ∈ x i)
      let W := Finset.univ.filter (fun a : D => (C.wires wires).getD (tap a).val false = true)
      W ⊆ live ∧ W.card ≤ w ∧ (W.Nonempty ↔ live.Nonempty) ∧
        (C.eval wires = true ↔ live.Nonempty)
  ∀ s : Nat, n ≤ s^L → ∃ C, works (4*(k*n+L)*s^(k-1)) C ∧
    C.size ≤ 16*((k+1)*(n^k+1)+(L+1)^2)) := by
  intro k n r hk hn
  dsimp only
  intro s hns
  classical
  let D := Fin k → Fin n
  let M := Fin k → Finset (Fin n)
  let b := k*n+2
  let L := 2^r
  let d := s^(k-1)
  let box := fun (x : M) => Finset.univ.filter (fun a : D => ∀ i, a i ∈ x i)
  have pos : 0 < L := pow_pos (by decide) _
  have hs : 0 < s := by
    by_contra! hh
    have he : s = 0 := by omega
    change n ≤ s^L at hns
    simp [he,Nat.ne_of_gt pos] at hns
    omega
  have hd : 0 < d := pow_pos hs _
  have hL : L-1+1 = L := by omega
  have nk : Fintype.card D = n^k := by simp [D]
  have cap : (Finset.univ : Finset D).card ≤ (k*n)*d^(L-1+1) := by
    rw [Finset.card_univ,nk,hL]
    have ek : k-1+1 = k := by omega
    calc
      n^k = n * n^(k-1) := by rw [← pow_succ', ek]
      _ ≤ (k*n) * ((s^L)^(k-1)) :=
        Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hns _)
      _ = _ := by simp only [d,← pow_mul,Nat.mul_comm L (k-1)]
  obtain ⟨c,hc,small⟩ := layers box (k*n) d (Nat.mul_pos (by omega) hn) hd
    (by simp [M,Fintype.card_finset,← pow_mul,Nat.mul_comm]) (L-1) Finset.univ cap
  have hcol (a : D) : c a < 2^r := by
    have := hc a (Finset.mem_univ _)
    change c a < L
    omega
  let input := fun (i : Fin b) => (fun z => z i : Sig b)
  let A := Set.range input
  let lab := fun (i : Fin k) (j : Fin n) => input ⟨i.val*n+j.val,by have := idx_lt i j; dsimp [b]; omega⟩
  choose p bp vp using fun a : D => aggregate (A := A) Finset.univ (fun i => lab i (a i))
    (fun i _ => ⟨_,rfl⟩) true
  have base := GateBridgeN.start (F := id) input (fun _ _ => rfl)
  obtain ⟨m,hm,nc,hnc,sch⟩ := (family Finset.univ p (fun _ => k+1) (fun a _ => by simpa using bp a)).run base le_rfl
  simp [nk] at hm
  obtain ⟨C,tap,fan,back,out,nots,size,rep⟩ := selector _ sch p
    (fun a => Or.inr ⟨a,Finset.mem_univ _,rfl⟩) c hcol
  refine ⟨C,⟨fan,back,out,by omega,tap,?_⟩,?_⟩
  · intro x
    let z : Fin b → Bool := fun i => (inp k n x).getD i.val false
    have ze : List.ofFn z = inp k n x := by
      apply List.ext_getElem (by simp [inp_len,b])
      intro i h1 h2
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ h2
    have pe (a : D) : p a z = true ↔ a ∈ box x := by
      simp only [vp,ite_true,Finset.mem_univ,true_implies,lab,input,z,inp_lab,
        decide_eq_true_eq,box,Finset.mem_filter,true_and]
    let W := Finset.univ.filter (fun a : D => (C.wires (inp k n x)).getD (tap a).val false = true)
    change W ⊆ box x ∧ W.card ≤ _ ∧ (W.Nonempty ↔ (box x).Nonempty) ∧ (C.eval (inp k n x) = true ↔ (box x).Nonempty)
    have (a : D) : a ∈ W ↔ a ∈ box x ∧ ∀ b ∈ box x, c a ≤ c b := by
      simpa only [W,Finset.mem_filter,Finset.mem_univ,true_and,ze,pe] using (rep z).2 a
    have sub : W ⊆ box x := fun a ha => ((this a).mp ha).1
    have ne : W.Nonempty ↔ (box x).Nonempty := by
      refine ⟨fun ⟨a,ha⟩ => ⟨a,sub ha⟩,fun hx => ?_⟩
      obtain ⟨a,ha,hmin⟩ := (box x).exists_min_image c hx
      exact ⟨a,(this a).mpr ⟨ha,hmin⟩⟩
    refine ⟨sub,?_,ne,?_⟩
    · suffices h : W.card ≤ (k*n)*d by
        exact h.trans (Nat.mul_le_mul_right d (by omega : k*n ≤ 4*(k*n+L)))
      by_cases h : W.Nonempty
      · obtain ⟨a,ha⟩ := h
        have hmin := ((this a).mp ha).2
        have sm := small x (c a) (by simpa using hmin)
        simp only [Finset.univ_inter] at sm
        apply le_trans (Finset.card_le_card ?_) sm
        intro t ht
        exact Finset.mem_filter.mpr ⟨sub ht,le_antisymm (((this t).mp ht).2 a (sub ha)) (hmin t (sub ht))⟩
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]
    · simpa only [ze,pe,Finset.Nonempty] using (rep z).1
  · simp only [nk,zero_add] at size
    change C.size ≤ 16*((k+1)*(n^k+1)+(L+1)^2)
    change C.size ≤ m + 2*n^k + (L+1)^2 + 6*L at size
    nlinarith only [hm,size,Nat.zero_le (k*n^k),Nat.zero_le (L^2)]

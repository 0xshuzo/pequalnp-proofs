import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27927



noncomputable def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

noncomputable def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

noncomputable def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

noncomputable def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

noncomputable def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

noncomputable def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie


noncomputable def Trie.get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

noncomputable def Trie.root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
noncomputable def Trie.left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
noncomputable def Trie.right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

noncomputable def Trie.set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

noncomputable def Trie.All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem Trie.All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem Trie.All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem Trie.All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem Trie.All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem Trie.All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩


theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

noncomputable def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

noncomputable def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

noncomputable def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

noncomputable def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

noncomputable def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

noncomputable def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

noncomputable def stop : Cont := fun _ _ _ _ _ _ => false

noncomputable def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

noncomputable def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

noncomputable def fuelW : Nat := 1024

noncomputable def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

noncomputable def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

noncomputable def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

noncomputable def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

noncomputable def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

noncomputable def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

noncomputable def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

noncomputable def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

noncomputable def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

noncomputable def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

end PEqualNP.Outside.L_lib_27927

namespace PEqualNP.Outside.L_lib_27927

variable (a : Nat → Bool)

noncomputable def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

noncomputable def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

noncomputable def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

noncomputable def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

noncomputable def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    ·
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    ·
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h

          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end PEqualNP.Outside.L_lib_27927

namespace PEqualNP.Outside.L_lib_27927

theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h


theorem perm3 (x y : Fin 3) (h : x ≠ y) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ x = 0 ∧ σ y = 1 := by
  revert x y
  decide

def cnf (V : List ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) : List (List ℕ) :=
  [2 * (3 * a + 1)] :: [2 * (3 * b + 2)] ::
    (V.map (fun v => [2 * (3 * v + 1), 2 * (3 * v + 2), 2 * (3 * v + 3)]) ++
     E.flatMap (fun e => [[2 * (3 * e.1 + 1) + 1, 2 * (3 * e.2 + 1) + 1],
       [2 * (3 * e.1 + 2) + 1, 2 * (3 * e.2 + 2) + 1], [2 * (3 * e.1 + 3) + 1, 2 * (3 * e.2 + 3) + 1]]))

def asg (g : ℕ → Fin 3) (x : ℕ) : Bool := (g ((x - 1) / 3)).val == (x - 1) % 3

theorem lpos (g : ℕ → Fin 3) (v k l : ℕ) (hk : k < 3) (hl : l = 2 * (3 * v + k + 1)) :
    litVal (asg g) l = ((g v).val == k) := by
  subst hl
  have h1 : 2 * (3 * v + k + 1) / 2 - 1 = 3 * v + k := by omega
  have h2 : (3 * v + k) / 3 = v := by omega
  have h3 : (3 * v + k) % 3 = k := by omega
  have h4 : 2 * (3 * v + k + 1) % 2 = 0 := by omega
  simp only [litVal, asg, h1, h2, h3, h4]
  cases ((g v).val == k) <;> rfl

theorem lneg (g : ℕ → Fin 3) (v k l : ℕ) (hk : k < 3) (hl : l = 2 * (3 * v + k + 1) + 1) :
    litVal (asg g) l = !((g v).val == k) := by
  subst hl
  have h1 : (2 * (3 * v + k + 1) + 1) / 2 - 1 = 3 * v + k := by omega
  have h2 : (3 * v + k) / 3 = v := by omega
  have h3 : (3 * v + k) % 3 = k := by omega
  have h4 : (2 * (3 * v + k + 1) + 1) % 2 = 1 := by omega
  simp only [litVal, asg, h1, h2, h3, h4]
  cases ((g v).val == k) <;> rfl

theorem edge_sat (g : ℕ → Fin 3) (x y k : ℕ) (hk : k < 3) (hne : (g x).val ≠ (g y).val) :
    ClauseSat (asg g) [2 * (3 * x + (k + 1)) + 1, 2 * (3 * y + (k + 1)) + 1] := by
  by_cases h : (g x).val = k
  · refine ⟨2 * (3 * y + (k + 1)) + 1, by simp, ?_⟩
    rw [lneg g y k _ hk (by omega)]
    have : (g y).val ≠ k := by omega
    simpa using this
  · refine ⟨2 * (3 * x + (k + 1)) + 1, by simp, ?_⟩
    rw [lneg g x k _ hk (by omega)]
    simpa using h

theorem cnf_sat (V : List ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) (g : ℕ → Fin 3)
    (hE : ∀ e ∈ E, g e.1 ≠ g e.2) (ha : (g a).val = 0) (hb : (g b).val = 1) :
    ∀ c ∈ cnf V E a b, ClauseSat (asg g) c := by
  intro c hc
  simp only [cnf, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with rfl | rfl | ⟨v, -, rfl⟩ | ⟨e, he, hc⟩
  · refine ⟨2 * (3 * a + 1), by simp, ?_⟩
    rw [lpos g a 0 _ (by omega) (by omega)]
    simp [ha]
  · refine ⟨2 * (3 * b + 2), by simp, ?_⟩
    rw [lpos g b 1 _ (by omega) (by omega)]
    simp [hb]
  · have hv := (g v).isLt
    rcases (show (g v).val = 0 ∨ (g v).val = 1 ∨ (g v).val = 2 by omega) with h | h | h
    · refine ⟨2 * (3 * v + 1), by simp, ?_⟩
      rw [lpos g v 0 _ (by omega) (by omega)]
      simp [h]
    · refine ⟨2 * (3 * v + 2), by simp, ?_⟩
      rw [lpos g v 1 _ (by omega) (by omega)]
      simp [h]
    · refine ⟨2 * (3 * v + 3), by simp, ?_⟩
      rw [lpos g v 2 _ (by omega) (by omega)]
      simp [h]
  · have hne : (g e.1).val ≠ (g e.2).val := fun h => hE e he (Fin.ext h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact edge_sat g e.1 e.2 0 (by omega) hne
    · exact edge_sat g e.1 e.2 1 (by omega) hne
    · exact edge_sat g e.1 e.2 2 (by omega) hne

theorem main (E : List (ℕ × ℕ)) (V : List ℕ) (a b : ℕ) (hab : (a, b) ∈ E ∨ (b, a) ∈ E)
    (fk : List ℕ) (W : ℕ) (words : List ℕ) (h : checkW (cnf V E a b) fk W words = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro ⟨col, hc⟩
  have hne : col a ≠ col b := by
    rcases hab with hab | hab
    · exact hc _ hab
    · exact (hc _ hab).symm
  obtain ⟨σ, hσ, h0, h1⟩ := perm3 (col a) (col b) hne
  apply checkW_sound _ fk W words h
  refine ⟨asg (σ ∘ col), cnf_sat V E a b (σ ∘ col) (fun e he hq => hc e he (hσ hq)) ?_ ?_⟩
  · show (σ (col a)).val = 0
    rw [h0]; rfl
  · show (σ (col b)).val = 1
    rw [h1]; rfl

def E0 : List (ℕ × ℕ) :=
  [(0, 8), (0, 9), (0, 10), (0, 42), (0, 55), (0, 65), (1, 2), (1, 38), (1, 43), (1, 66),
   (2, 3), (2, 17), (2, 28), (3, 27), (3, 46), (3, 66), (4, 8), (4, 11), (4, 18), (4, 42),
   (5, 12), (5, 19), (5, 20), (5, 58), (6, 67), (6, 68), (6, 72), (6, 73), (7, 25), (7, 74),
   (7, 77), (8, 34), (8, 76), (9, 14), (9, 26), (9, 30), (10, 22), (10, 30), (10, 49), (10, 52),
   (10, 53), (11, 34), (11, 41), (11, 60), (12, 36), (12, 47), (12, 62), (13, 15), (13, 27), (13, 39),
   (13, 77), (14, 55), (14, 68), (14, 73), (15, 38), (15, 43), (15, 50), (16, 18), (16, 29), (16, 31),
   (16, 32), (16, 42), (17, 27), (17, 74), (17, 77), (18, 40), (18, 41), (19, 59), (19, 67), (19, 72),
   (20, 23), (20, 59), (20, 62), (21, 23), (21, 35), (21, 49), (21, 62), (22, 40), (22, 54), (22, 65),
   (22, 70), (23, 37), (23, 51), (24, 67), (24, 71), (24, 73), (25, 38), (25, 46), (25, 50), (25, 64),
   (25, 66), (25, 67), (25, 69), (26, 54), (26, 63), (26, 68), (27, 32), (28, 29), (28, 43), (28, 74),
   (29, 39), (29, 69), (30, 42), (30, 63), (30, 64), (31, 36), (31, 40), (31, 70), (32, 39), (32, 46),
   (33, 41), (33, 44), (33, 48), (33, 60), (34, 71), (35, 44), (35, 48), (35, 51), (36, 58), (36, 64),
   (37, 59), (37, 71), (39, 43), (40, 52), (41, 52), (44, 71), (45, 59), (45, 67), (45, 71), (46, 65),
   (47, 57), (47, 63), (47, 64), (48, 49), (48, 52), (49, 56), (49, 57), (50, 77), (51, 71), (53, 54),
   (53, 57), (53, 63), (54, 75), (55, 61), (55, 76), (56, 59), (57, 62), (58, 70), (58, 72), (60, 71),
   (61, 71), (61, 73), (68, 75), (69, 74), (70, 75), (71, 76), (72, 75)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
   75, 76, 77]

def cert : List ℕ := [
  0x10e62202488503c0185c98303a2288002c1ee4e48185b0861604501800c0084493e00a180b5a0f0de3ec7f9073068b8001ad0040684309e2805781203c0c662d1f09204001c3d0160468d43f92a09e370bd0400fa48cbb93411c8d84001710a4cc4192f2580cc6b23925277c912382f281c959e921671c9a9ee0006b4af0240843e89d0dc19856d1ea3611e48c6b23a0f8058429360fe4a8bd0402f236c2600e0f62482588c04001c11a3509e364900312ee8188e9d621671c9a9ee0006b4af0240843e89d0dc23c330aca3c01a11c6904519c5b01f0f80565bcd28fd338000b50481f43351d8251b26b86a92e24c0c84001724a780419322548e091a39000428210fa2742106b0cc4740b8879ab21a6786c02519408c6a9ac1926800010a1ac33091a390664b4f09291844981903e018494f184118c4f01b13f46e000210fa2743309512247008c659a1192668920321f00ac939e41fa718000fa1984889fa37032244a408d2564e01a88002e4dcd808325e0009a08411c35d1b0261be6d06d8d42c40f02500e2c22582688d0005786e04e0468d40382112408c4687a02c1300707f25413c6e07d2465e82008e0325dc9a08d256244a408002e4e01a8852664dcd808325e4b0198d604a4a4ef8d5358364d592206443817125342434cf0ca046334d297940e5b81f15a0765b4691593ac12c6b84601a470188c93341146711f3b43e01597e082574fb1273c83f4e31812d85101b93e06c2880e1431924f46312b1862845b8400180e80597d30a0fc5f8391722d8101213bc2ecc510b38e4d4f716b41e000d689e2800901e0421701207d13a30e8d0e719600200089a332c8260000003428c8b11960020004da312c22600000032a8c0af098000000c7a2f2b6260000003068b8ac09800000097a2d2aa2600000022e8b0a909800000073a2b2946580080012a8a88e9960020003ba291482600000005a8a04c99600200014a27,
  0x1490484ef186084614c497f30c2e0100b71720e0058410ae0ec2a0040042ecc20070b6408161011140700313b38807c428f80561211d9273443f4ce0cc4825ad078ff20e60d1700035a0080d08613c500af02407818c7d2492442300c87a02c2452187d126088038211181280707f25413c6e17a0805dd0315807656ceb84d1b04781891d48e23d2317948a2152215d4844d4f712734435cd510c05c43ccf90b38e000d6940048334bf1202509201b9453f250cfa9800825681d97d3b2564eb0002805f8ae11d48e0946c9b11aa4b89c03510005c9b9471064b0001341ac21047a4606a4e4d893728e3601288e0323549708d2562000b89148620c9a87d2524d4f700035a3584217948a0c8929e02466b0950331a8094969331b24c0001261ac4a042a4407a59cdc96524a3881387a02c394a287f248384dd969398450179113a044d1980035a1f048a4307a59cdc96524a3881387a02c1f4948e528a1fc921780802400c88f28e5dc9a08d2564d81a88002e4e4d8885260360128d5358488191253c020c9912a0665ed0412d3d4384dd9353dc5a4e611405e444e812734435cd510c05c43ccf90b38e44d1980035a3349415d484060459391122f47b02a080030799c107e3149d23f0861600300200a1687a9142000b03801420622c3988803c0180ea402d683c378fb1fe41c001ad0040684309e2805781203c0c63e86624107c5b4d216f1a63281184801a324cd04519c3e0158fd2301c80a07110e11c420002d41b87d0cc03a900100b717e2ecc383e0186002097f3f01046497d3b25081b91c062514fb1213b05701d95947856d1e91f3ba374db18408461d1a0b9306400161031161244298345c000d689e2805781203c1fc3e86613a08407d1f82016e2fc5d98707c030c00412fe7e0208c92fa764a10372380c4a29f6242760ae03b2b68f4aca3c19a8ec8f9dd1ba6d8c204230e8d09d9c11e40a87d9171ea45038014,
  0x124a7807d2402540cc66a482d683c7b9150e40503888725a7a8ae2530006b4431400481b82017e03a4809425449823d2317948a215220d735a490191273c84f81b13b18a0f80612334010d250c80464f4e28cb3363e9200cd4904a4f415807656ceb91e062475239353dc5ad078f722a1c80a07110e000d6886280090370402fc0749015c4a6088629981865c08c0301480748d87c1521e40c00502a1b80700418e658098641e00a40624f1da6f88202d2129440b87e0161b0c8044326940538e11de3908ba2c31e8bc0005e0a6040591060c4948828c4044190090c749c19c800190e02d00f81200830cca0b12f803c310ec052020018f13800343500014c3b8080b20c402884a5102419482867200310110b403e30cca0b12f83b0148f13804201690549e31d270190fe034368a71c23bc720000bc14c591060c464d280281d63d0748660c0044050030ba3d4048681ce8ac0005e0184152780502e1ec0a8772300c05201d2366645497222e8b0000a603031d271941840887602918e5c8789c01500748402d14a1dc828680280140400302e1f80586c14e384778e401a1b40c87f00014c83193188645269221180643d01612290c3e89304401c1088c0940383f92a09e370bd0402ee818ac03b2b675c268d80006b41217811c5708fa4c2442300c87a02c2452187d126088038211181280707f25413c6e17a0805dd0315807656ceb84d1b04781891d48e574f508f48c5e52292c0662152212b3c035cd692406448cd01273c83201193e06c3352413b18a4a46103e01810d251213bc618211853125fcc30b80402dc5c8380161042b83b0a8010010bb30801c2d9020584044501c00c3dc8a81f1101c80a13d38a32ccd87122e3e9248ff20e1bc7d9353dc60d1700035a0080d08613c500af02407818d2582a1e67047a9382740d84401827e31c458be0002189e0f60869281b13d3c64fc63924064108061233be0fc61128,
  0x125e4b0198812683591c9293be5d8201224705e50397b1b84ac6195a07613807040018564eb04b1ae0fc5f91c0622d8101213bc2ecc5186084614db04d1aa3712e13b3823351d8f20543ec8b8f52281c00a0731101244281e00c0744510005840c2d8060040142a11f3b42e4c303a0165f82083d16a604fc95d3ec3dc9c84317c1680814406e2280c0591da50cf90892766702314807066cb697d2d451cb383916c2792b06f1f63fc8390b38e5ad0794b3f867d0d18345c000319ad0040682b1c9048218a015e4ba0ecada3d2b28f0001ad0485782115c23c3e86613a1b89700180b0d20243110605a038021092f004c3b000020030820af4b61a48302d01400c82a4f01a1b4c90443221f80b0050329640a86e012188070042125e00987618e4185701e0cc048569740ca3fc592581565e4df04c38695ce08a805c024188ac0be3e4980342667b4538e10a403c288e60aa3a0088720d404c349100da448c7a2f25e8b416a28000754e88624b4088629981865c08c0301480748d87c1521e48ba2c000298630194b2088629981865c08c0301480748d87c1521e40c00502e1f8c804418e658c986d1e00a4060031da5f00a86e0121885801f01c0105a9750261d85701e15a5dc0586920c948538e11de3908ba2c31e8bc0005e0a6040310aa164960110c3328314828ec052190090c749c3c4bf067200064380b403e048020b12e603c3a0aa03c2b4bb9064a42ccc01a208e6950e8af2f629c708ef1c8685190000bc14c0806238695c100b93122dcc29840845f0209873bc604ed9204a84a52a81c00c07c459020585fcb59010b41042b8a0038010010bb17628c5c0070aa0f1258ff20e1bc7d96b41e60d1700035a0080d08613c500af0240c6958d1126064331201253c63ece293c494108061233be0fc610f722a1c80a07110e000b50860dc1000e9294aa0d89f9e42763149303207c030919a00869286402327a7146599b,
  0x117a4047f90726a7b8b5a0f2d27308a02f222740d5a2036e898c1a2e0ee8a489a3300018cd6802034158e48864ca91842a441ae6a88602e24e6888799f21671c9a9ee0006b44792819a990199293be4b4f51224705701d92b186564fa0400185012f83f17e4ece08b60403351d8f20542e4c18fb22e3d48a1000581c00a1031161cc4404910a1bc7d8ff20e0003196a0843d85d15a2fc07d318880e40500f0060e24500e88a1e80a88002c1ee6408185b1800840300217e64802860350120c504334e500c493d1e64dc378fb17a4047f9070061400d88000018c199aa31821d3119217c084d4048182634d3a091bc098af23d1ba6d8c204230e7789003123a35c6d8d40940382688d04401c108920f40583f92a09e370bd0402f281c8f9d72ee4d03e9232b40ec4001711c8d8ae9ea10a4cc4192f2580cc6b23925277c9123827670466a3b1e40a87d9171ea450380140e62202488503c0180e88a2000b08185b00c008958c300a15c2000c1ee4e4218be1140604493b2900e0ac9f428e7c41f8c8280980378fb17a4047f90721671c9a9ee2d683ca59fc356880c1a2e00018cd6802034158e482410c9840301d4a807c459291844081603e018404c18411802e0100b74be5fd2f1213bc2ecc5186084614db0dc04c37cc68f727210c5f0c00422280c0bf324224a084d11a6a02402200e69d048db3640844a95e4ba1bc7d8bd2023fc8390b38e5ad079ab44060d170000c66b40101a0ac724120862809801b9453f250c649800821000617d30a0fc5f800280108bf0b74be05c429331064bc960331ac8e4949df2448e09d9c119a8ec7902a1f645c7a9140e0050398880922140f00603a2288002c1024d08185b2ec100030022f281cbd8dc25630c028572b40ec2700e080030ae9f62b2758258d707e2fca20372380c45b0202867e08f9da172618378fb1fe41c000630040688516a280130210f6174480bfa5e02e21499883,
  0x113c9b4259bb1e06e4508580200980405b1dc0ac4e82944e0002b1bc33e9b0108c13262fcc79aa0903d0151a72803cc9b8864d46c8251b544a6a50f9b71407182682a0107150c0271362f4808f722a1c80a07110e0700301f116408161010b43fc8386f1f60a5138000c66b40101a3900144f19b4d6908ae03b198900ad9e91f671495033278928968c4084030ac9f407e320a0256252954b5a0f08215c7b9150e4050388870380180f88b2040b08085a1fe41c378fb2be830128910f00543a91f0ee8a40006335a0080d00513c6cc4326a48c215220d735a490191273c84f81b1233404ec628c80460f80613d38a32ccd84317c3e92008a030335320892822380c9a8090234911a74126acc987a02c2452195e0783001087d24c584d98bf3185981e8dc04c5948c8db1a81d00a84a01c58c4b87f1281e44884f11c0912a1294aa21d3404d1b0478189413ee474ec97c082604b614b2d21bc7d8bd2024d4f716b41e5a4e611405e444e817f30c37cdb9213bc618211853121dd1498345c44d198000c66b42001d17228d348372867c8a28ca2900e02100c28e4e81f8bc000100a514010e9a0100b930c2dc5c97e0820e0059812d80f45c0a203827d3317d3ee5001b9451942ec608420181042b83b0a8010011433e4284b40070c25201c18c4c451c9d03f178219329ab44067d0d14b3f800c2801b1000003183335a158e4a670201647685b16a6702303c01666cb683916c0002b19e07427d3324610a9106b9ad2480c8939e42466809f03619008c9e9c519666c7d24019a9909d8c52529541f00c08215c0200200e16c8102c2022280e00603e98cbf9da2b675c8f0312427785d98a23a35cc3042094038c29b609a3546e0261be6347b9390862f8600211140605f992112504d404811c064d3a091b66c8469222bc0f03d01612290cb0a0d0fa498da04a2cc0f4d991f2ca4643a0152c625c3f8940f22442788e048984378fb,
  0x14f0254af03c04001cb0a730006c8b10220489dcd6924064359229273c22149992c0664a4f415807656d0395d3b05e02012006247cee9771b44746b9840841280718736e13c6b0de04c36cd917b4e85781e0914865844b07d126134469353dc60d1700035a4a8910dc2c408d3b1ad2480c86b24524e784429332580cc949e82b00ecada072f0100bda742ba760900312ee3688e8d709403848a4309e3583e89309a2346f02604401c6d9b2042254af03c2c29cc12a722467889d03627e70cb1a0b1ec0a8d52621e64dc430181169c06e9b623e768c20422fc104c398a30261c5e90126a7b8c1a2e00018c199ad0846307a0fa1985f0d31b21104a89e0bb4ea0644692211e9c43d01610a4d83f92a0004d0951220f8240bda7402a1e49087511e6d82502000e6d50682312c1dd14800364090b0a730624746b9213b01280715c07656d0384d1b6564f41780804a01997b26c4b4998844e22380c9772502349107a02c2452187d24c5981e9652321d00a87f1281e44884f11c4d4f7169398450179113a01dd14913466000d692a23c48812a723c24b0199260644a49892535a2000b8d648c20c960002684a89108f1089c44b9620780912e15f364574f50da04c4b0198df31a4a4ef8c00424891c1614142fcc913b3826a0240f20546aca10f72720005e1ad0843d07d0cc34c4a88f0dc1169c04b9620780912e15f364368130df31a300109614142fcc91a80906aca108a0302249d948070574fb14b3e65101b8dd36c50cfc11f3b46102117e08261cc518130e2e8101411904ec628b717e21c5e18345c0005e1ad0842e07d0cc28c5f0d303f4de9984f26d076150cfa6c37a5444b01a1265304aa2a00018cd6802034158e40054dc2e45b02007002c5ca6907a2d45101c0b40405096e0b23b4ce0463369accfa6c37a5444b01a1265301d85408215c5d9840380180f88b2040b08085a1fe41c4aa2a00018cd6802034158e4005,
  0x10402ecc5186084614ee97f3b460d170000782e04f11f5020805d98a16e614c30422f8104c29dd2fe7688f27f1124eca40383025b0a59691440705096e338118cda1828e7e8e204d38e9f4c1a2e00018c199ad3906781e0423182e0240f41f4278951b25000d89f9c327a3187b02a0800307993707e2f0430181169f89d9e22449e05e90119a8ecb5a0f00018c199ad3906781e0423182e0240f41f4278951b223c2213f83b2b681cac9f42f0100a02342f63701288e30c1082700e30a6d8268d51b89c025a7c34e878e204d38e9f49d9e22ba7a8bb93410005c4192f1ac8e466a3b2d683c859c710a4cc9603325277cc1a2e0002f0d69c833c0f0210b80903d07d09e2546c88f1231169f80402b14009c4d9b6094668231b544a6750c82944e000cf1b238e9f4040271360ac5019a08c6d82519d4326d5069c609a5801e1633687150f15f412378131a64e0374db18408461cef1200624746b8db1a80a51398345c0005e1ad390678210f41f4330951b223c22c25a7c01009c4d82b140668231b60946750c9b541a718269600787150f15f41258c4b9a64e0090038dd1aa08c4682944e0005e1ad390678210f41f4330951b223c22c1004d4f6100bca072f6370ad03b09c038ac9d609635c8e031242778c304230a6d8268d51b89c08fa79114060439372ee4d07902a10005c7b9c32ba7a8429331064bc9f0362580cc6b239276788949df2449e05da7527a318958c31122f42000c07e9bcd9a2434e878e204d38e864ce0463365b4be96a28e59c5e90121671c7a91419a8ec7d9170e0050398880de3ec248852d683cc1a2e00018c199ad3906782118c17007c4fa7a4c65fced15b3ae0003196a08407c5d0f623e9e4130db1a837cdb84a01c6182104d1b0614ee91e4e413c470244ee08d3b163416374c61aa4c42f810886030304c808b2723d8150f33824e91c0bd20260d170000c60ccd68423183d07d0cc36422095122,
  0x151225cb103c0488fcaf9b21b40986f98d1800846e9b62c28285f992308108d404830e628d5942174080450182823209d8c516e2fc438bc17a4047d9170e0050398880de3ec5c9832000b08188b1fe41cc1a2e00018cd684203e3301e1a613c2201fa8800c0744501f50a4001618d0c240c2d8060040154301b10000c280ff20e0003195033c720d6842066a1c7494c0721593714f0ba00c2801b100000319503906b41980550c25cb103c0488fcaf9b21b40986f98d180084b0a0a17e648d4048356508450181124ec6e9b62900e0c20422965a4c398a1440705d0201425b8a08c82763145b8bf10e2f0ce04607c030d3a1e336860a39fa08230ce204d254a00e3a7d366a0c1e85513e9e80300219a8ec5c98300a1687d9171ea4508002c0e00508188b0e6220248850de3ec5e9011fe41cb5a0f0061400d8803068b80006333c720d68420666300fa8512e5881e02447e57cd90da04c37cc68c0042585050bf3246a0241ab2842280c089276374db1480706102114b2d261cc50a20382e8100a12dc5046413b18a2dc5f8871786702303e01869d0f19b43051cfd0411867102692a50071d3e9b350627d3d0cd4763ec8b8f52281c00a0731101244281e00c2e4c181d1144001618d0c240c2d8430b00f42a8060040153719f4d8725339bd2a22580d16b41e24ca60571d206c400030a06b02494c0720c8051af44453d008351621bc7d8bd2023fc83837164545011b144660d17095454000319cf39aa10060411920fc6294206e4e91f9413ee5f02098130e2e8100b71720e00597f2d60ec5b8a0038514f98a32d25281c147504524fd8251227182687802a7151215f4181d48f8ff20e3351d8fb22e1c00a0731101bc7d84910a5ad07877452000319ad004068e403c0842e00f89e366a0d2b1413e221c9d15f4180944887802a1d48f877452000319ad0040684f1b328ea080e0a32d82845b9800820e80597d30a0e45c8b6,
  0x11d01b4891c11500b80483115817c7c9300684ccf692f45a0b5140000c42c8621d5236a4c028170fc05437190088038021930da04c3200c49e410169091ee1800885d1ba140078534a441d488551d017c7c9300684ccf698f45e4bd168000c42c8ea8181d8041490443221f8c986d02c0140600302a1b80486201c0100987615c0785597316007c5a97e1e00a4779bf15a5dc0586931e8bc000b20303b008107522128daa0d36647cb003c0e8054b18970f22443ba29000578db0255209706e9b623ea30c20422ba7d8c398a2be824a2037174080d326f2823205b8bf07c03020a8e276a2c5e9010861605c9832000b08185b1fe41ca39672fa5a8a19f23068b8001ad0c601c4f8fa1985241228f4e069d0488a03021c9b8f20543d4c78be042304c68de04c36cd915e4b83754691f5185dc9a08002e574f508526620c9792c0663dce18d64724a4ef93e06c4891c13d18c4ac6190b38e2249d9433e4000d68bc0845f07d0cc2920909d04151c100bca072f6370ad03b09c038ac9d609635c8e031242778c304230a6d8268d53068b80015c2ec4786ea8d06e514fc9413e8600209580765fced15b3ae000be1422b847d462243649dce204d0469d8e4a202c682cd50483526486e98c34e5005f02110c060609901164e47b02a1ea450380140e6460958c31f80ac2000c2467887c9c41e67041f8c50de3ec5e9011124ece39fb0006b4318421f45241213b5169d8112772c682cd50483526486e98c17c084609901ec0a8799c104a9c89d238246a249e8c625630c2000c07ea204493b2900e0a59691440708fa8117a4047a91417260c8002c20622c7f90719a8ec7d9170e0050398880de3ecb5a0f1422dc1d00b0722cca39fa34e878d9a24388134e3a19338118cd8ec00018ccf1c835a1082401f07815c4f28a0543cc9b8f73862180c13e06c22d3f13b3c447d40800178678e41ad0841207a0fa1700f0d909e1104a89e123,
  0x10ae2192b00400406c400030a0000d686300c0904f14a28057819aa200c0744501b1004001603201440c2d8370a40007f01e06801d509b63081086e25c30e8d08fa8117260c8002c20616c0300200aa741b8af1a4090688cc08c034228832ba7d80d2562880dca0a9f092a701e8b81440704fa9b17a4047f90719e698b5a0f1425a0a19f2276a2cc1a2e00018cd68fa292090210862bc724010cc540a382000c2fa7dc1f8c80002f0d68fa2920902113a1985054f80c082a381f8c82fa764a00372380c4a29f6242760a19f20002f0d68fa2920902113a198478aea9e166159338380160c80503b0a80d4288000c66b4e483c06c0154e8231966906499a2d80f87c02b2de34c7e8d00005a87d0cc092a70c317e0822e0101813f22ec5d94406e0f0059411902dc5f83b0a80f8060040041054700751e5f4b503916c2f4809433e44ed458000c66b47d149048108010cc13ea6c261bf21a704540680260b80486d2240c45602d450000351c23aaa69270a71c23181105201e30cca0511c63b14a0551d07514c000188044830181482c94c8281d23cc758670bc044060030ba3d4048682080b48497815c07855a970c2a58e1a9501618c3587215a1d473a2b000044830a41647514c047346870d29813801305a01f37e5e4589733428c8000b23842ad4b81d152430538e10d804c2900f0d2440288e63a013ce99ec2600d0998fa0aa37c97a2d0001a8521d40c2a58279d122074c558680260b80486d21e0c45482d450000351d4386a54078511ba14c7205c0223b8148611ee3c4bf10805a2d00f9052ec2c4b98aa03c2bcbd9c209817c7c9bf21a704541300681a00982e0124ccf686d224154740311581ac390ad0ea4bd1682d450000089061643b0eaa940221847b85d1ba4201685001e41cdf8531c83b8148f12fc2d00f9052ec2c4b98aa03c2bcbd9c20986fc868680262b43a86b0e4041490ed328308110c73320643e055,
  0x1030225578fb19e1180686f10c1144181a00c19c8481f11622c5f13f18e0002181c0902f8d31035620ac7c9c41fa4609d0360e40509e9c20e24500013e0dc3e87aab00906acc98c00422f5569a92823d49c00017c6983306e112abd0415c48e5e82011c0625e46d91f1b05fcc31213bc6182118531260d170001725d8a004d55c050399150e23f07b02a0c80487998e0c6404000660dc3d05eaad4126982415e5206ad101b71406a4a09c809a0a8040880307150c02713621d3419a08c52d5519d1da71d3e85802027d3319f4d80ec5d0411806cc8f87402a1e44882944e1dd148003782e41288a2801682b2ac412579481a60906dd131ab4406a4a09c809a2200c1c53f421d3414607052d551c74fa67d3609f16c15c599b323e1d00a8791221dd148003781001288a2805201caab08c66d0c19d2dc710268a0038724fe0a32d20004f19e38c52d552682967f0432653909b8001ad0805000105600a18c0d2a92325901e87402a59c930791221f1218244902400c9413e8234959580762000b95b3d220c9912a0662152208f4c8575211293be488191253c64f01b13f18e4b4620420180fd539213bc618211853125fcc30411802e1520380160ed528075420d4570d004835cd513b38834c6681f10a430170f80561211d92734443ccf8fd33833cd310b38e5ad07969398450179113a01dd1498345c44d1980035a3f81e0fa19aaa09108c0321e80b0914861f49316607a5948c87402a1fc4a07912223d3202454c4a461169398450179113a01dd14913466000d68cd2fc4801faa719050124129184000d68cd2fc4801203f54c2c81b00a39c1381985039a8040100229ca8c02854396884001ad0680181daa505840cc21010b42e8100040042dc5c8030a60007f0061700e55204b376858dc8ef2e40fc2b0102ea7fc2d8eb2a00e4a685c0040082c8b400a150b8a1237a5444b01a1265304aa2a0006b40314e076a8d34041,
  0x11981180684519c0755d0f805633cd30495383ed5d96b41e000d69000042189d0be0ac330921c91ec3f15e80200e16c028512040b01a00a1fe2241988000040001036036af0191273c848cd013e06c3201193d38a32ccd800274330920fb5764587c02b0dc9000016a1983f00e8fa57408c649a019666c910321f40ac939e41fa7187c91627c0d83701427a708389141e80a879ab80004e85f0cc2483d831072572048339030ca3f0600210e00505e98e0de44c000be0c41c879ab800401c2a8050ba0f00594e5660e45980035a0e80105756e824af03c34cac4b09b317e6306e0261b63502500e09a36cbc0402f6ad4248cd1a4090688ae03a2041a00a2040b01b8b21fe1641985039c1380100239a8040285d29cacc2b2b41465b0c00412fa7dcac9f428e7c4a02b225a3100385819e698e5a2137a5444b01a1265301d8ba20260cbf9861be6dcc304230a6242788e2c625cd991f2ee4a04192c11c064469220f40583f89412290c3e9262cc0f4b29190e80543c8912d27308a02f22274089a330ee8a4c1a2e12a8a8001ad17209421ab60664acf49292625681d88002e5750408526c0004112c2b05ed5a8382925a0a5aaa140070e3a7d13e998cfa6c0006f01d1b228c2882b2b407e5cd0b1753fe6e8259500726e47794d1d25c5091bd2a22580d0932982551500035a5382bab30583fc2c90356269d0495e078584d98bf318370130db1a81280704d55c124668d20483445701d1020d0050371640cc281ce09c008011cd4020142e94e072544ff97407e5cd0b1ba0966e47794d1d21595605b16a0f005839556524f914206e33cd317142472d109bd2a22580d0932980ec5d041180404c18df36e6182118531213c4716312e5dc9407a02c1f49316607a5948c87402a1e448969398450179113a01fc4a0070b022c5f14519444d1987745260d17095454000d68b904a10ca02b2320300108f60542f5568f55603cc9b886,
  0x106e2c88102c39c1387f859066140e6a01004adca72b319e698e5a210762e8809830006b45c84334c2f82bac804c374d98db3165801e0bc04258d058c13266a8241a943e7195514a070524b415f4182800e1b256827d3319f4d80ec5d0df36e6182118531260d170003782e4a31a617c2882b2c707656cf49593e84a8199404905752102558a4b4620420180fd5397f30c484ef186084614c484118060d1700035a2e46692858ca9c662c407c03021ab6082300bf986242778c304230a624c1a2e0006b45c82558a0180f88803aae8392b91fab0031ac3036af824a9c1f6aec679a62d683c809832763145f98c1b80986d8d409403826aae2ee4a02788e1be6dcc304230a6247b939114afc2bab70061581d8ba282320438bc37a5444b01a12653092ac12523081f00c086ad8208c011c064469220f40583f89412290c3e9262cc0f4b29190e80543c8912d27308a02f2227409a9ee2268cc3ba2912a8a8c1a2e0006b45c825198b100301d4d207d3c8bb3144781891d1ae484ef01b57c1254e0fb5765ad078cf34c2895a1473f4710269c9584495609291842380c88d244245219353dc3dc9c88a57e2fcc60dc04c36c6a04a01c135571411905dc9407a02c1f49316607a5948c969398450179113a01fc4a04f11c37cdb986084614c493b18a21c5e10130671d3e99f4d815d5b8030ac0f80604356c104601b323e1d00a8791220ec5d1bd2a22580d0932982551507745260d17113466000d68b904a33031ac358018d328fc57a06d5f0495383ed5d96b41e33cd300035a400010862742f82b0f6248330e4ac22664b01988448c4acf00d735a0009a08f250495609e32780d8922b927e718399180004e85f0f61981887eac00160e55583d16a5249d85a5582200c03b174104600003782e412886280158452bf048344660d315e118068365781144180019c40001048036af844072572078030634ca06d5e03715e348120d1,
  0x121a1a0098af0ec1b43981200803d6900d5a241d6606152c70d4a86b222748279d15a014d6781159c05c3d8a52e03b4ca0c2044314cc0000c43188c9d45a6110c987f3221b00c00501400c0a86e012188c7a2f0000580600f5a40442e8f50be3cc8202d1d00a08486a1d619c73a2b0001808300d5a20442e8f50be3cc8202d1d00a08486a1d619c060030161b0c80443261fc0c00502a1b80486201c010098730d804c3590b14c07483acc152388308df0a803c349100a239873a2b31e8bc000161483b0080523a2b40bb8ac03c418168ab2f2415279be0982bc3b00d0c8704870120081a80980f0dc1a4881093800500286d218740278f00520652c8a803a70d2b9d31ce3bc720a71c217c6f0170f6294b80ed328045670c2044314cc0000c43188c9d40a6b3c098692201b4861d009e2a00e9d31ce29c7085259a1ac390a52e0000619d4022b38140eb0ce3a47980c006178088090d01746e90405a14007909380154728f00523bcbe8b253041d660ed32802c3186152c1ac390a52e039d158001867500885259a03c2a8e50a2374780290b8044779bf0be3d8000ec0c014883acc4fa6cd061c609a5781e1c944058d059aa0906a4a0888030714fd087274519638a359467d3616136615d640dc04c69cc88db3162f0109bd2a22580d09329837cdb88b17c1080603f54e5fcc31213bc61821185312104600c13203d96498345c2551500035a2e4668be5969f4d9a0c38c134af03c392880b1a0b354120e29fa352504a3038110060a49f210e9a0a10372827dcbe0413025b0a5969082300bf9861162f8a28ca0002e4219a62c067851aca3ee5f0209404d0604b614b2d2289638575902fcc78f405469ca0147274219251bd2a22580d0932983cce093a06c4f4f192406448cef92858c49cd113f18e1080603f54e5fcc31213bc618211853121046018345c2551500035a2e4668f6592334242b11a40900e8811a22b81a00a,
  0x121a6f82606802670d4a8003a87003606a5c21e00b2d214c0740700415243009873000040060a40dab800e8a72e22a4710c4044150078c3328144718ec5bc14c739d209e1854b1d1220294850680261ac8706d0e6700260120086fcbc9052ec03c3a0aa03c2bd6e9c343a690239a33003bcbe8ad2e86851900018c060ea010166b7c1690938041d660f0052000771040c0148762de0261ac8886d218748278a803a744730a51c0140078551ca14c6f0f0052179278ed37c4112d80d0da648221910fc29c3c01600a1a4388150dc038020130ec63d17800030750080ee15eb752d90549e034369920886443f0165ae038020130ec2b80f0ab2f26f8261c343a690239a33002b4ba0b25b60456d05f1f2704541300680b8049333da1b4890311580643e11a0604656c98f45e6851912f45a0b514117458000310b418c7556e17c1d8a485801f022b6800062168060ea8b25b607c599801625ccd1047154078d2a1d15e5ece129a15a1d4358723428c8000b43aa0456d01f1666005897334411c5501e34a8745797b384a6835872020b6007ad715a5dc832d60da448ea2d31da6506102218a6600b87b3428c8000621683188cad943a708261a408e6fcbc9a33002a80f0b25242bc3b0190e0048021c11500b8048311586851902d450000310ec3aa2b0070105b042c532590d404c0c0050d21c40a86e0003180b06c01eb5c028150dc0652c80e00829c858110e41a94d1c32f62b80f0ad2e82c96a8130c8031278ab2ec410168170f64256a05f1f24c01a1333da154741d45a63b4ca0c2044314cc12f45a000310c62324196b0130d642c3487114c96407004030a4808a940da4480986401893c8202d212b502a8e81da6506102218a6602f8f92600d0999ed3a8b4c97a2d0001886311920c2c96a80f0a6390288dd1dc0a42e0111e2700308f70003b02a05e212b50148f13803bcbe90805a2c94b9052ec2a80f0ad2f4700261bf,
  0x101810d758f32262fc810645d01046000035a2e43106f23e3d976a452f093042a4411eb046b9ad24e790922bb27c0d87d02b27a7087eac01e80a8ae9f61ee4e4a2037114060a19f21124ec9a9ee04ab1466ae91f2458438bc2523089d8c52823201f00c086bac7991317e408322e8082300001ad1721883791f292bb1651614142896399f4d86a02405759069ca01472742180c0892703d0151ab3263dcc80c00422f57508b17c6f4a889603424ca6095454000d68b917c3c821aeb4fa6cd061c609a5781e1c944058d059aa0906a4a0888030714fd087274519638a359467d3616136615d640dc04c69cc88db3166f4a889603424ca60df36e6182118531222c5f18345c2551500035a2e45f04317aba9740652042f9658631f61b80a07322a1c48b8f65923e8158f93884e81b13d3c6490191233be4a16313f18e1080603f54e49cd10fd3381046017f30c484ef186084614c498345c000d68b919aba5738c720c2d480066024000310645d000c0486801ab44822de20eb30768e30a003c298e73a413ce89100d004c3690c0aa3885401d0c2a587799514e5c4528771880880a005186b383587202e1bc05863020b98eaadc0321f08d030232b648ba2c0001885a0c65ce1d80900415c0780787115a5e834013380b8436ae001ab4430a9614a3802800f0aab9435ae40a6b8c83a911da5f05597316007c59adf0321f08d030232b64eaadc22e8b000062168318082e60ec2b80f0120082b4bd00f5ae701708170f01b5700a603a294b80c2044314ca8ee052035688f11ca2a4710611be000631d40202a8761060d41557282218a654619701dc0a45201d1e2394548e20a803c288e63a013ce991114e42c000c63a83b02906b5c89482f8de000188080b220c14d7180f0a23982a8e23a013c5401d3a64445390b0d4b8436ae014a5c06102218a654298e43825e877029158078789c015e5e00686a000318ea0101543b084ae2,
  0x141c5881e1b6094585399b544a6cc4f1c609a098041c94340ac4e99e08c6757919b1d8158080591d45381c951404738271cd1620d0050a317016c5a83715e0f0058d20485342e0390a63446600257c0cc4004601a0680304519c7150f15f412075200f80561254e1a655e5249d8fb38a2200c13c49421c9b8f25d622c5f0420180fd788fd2303dc8a8671fa07c440720281bd780bf2041c47e0645d033cd316b41e72d1083b17410460101306095628cd5d20a51380035a2e4312f307052cfe1472ce7202689e03871d0c8a12dc000a41c41446757903123e9308ea472ba7a8bca452580cc42a4424e79047ac12567806b9ad27c0d8922bb27a7147d29c090af80d00603a950a08c8276314948c210e2f00185619e6989a9ee2d683c208c020260cbf986242778c304230a62412ac519aba40f8880e405037af00e23f0322e83068b8001ad1721881faf10664b4f512b3c057123924576470188fa05647d768fd5803dc9c88a030225779c54306682319d2dc2800e0a35dc27d3319f4d815d5b9411904ec6292918421c5e0030ac0f8060435d63e48b0f32266f4a889603424ca603b1741046017f30c37cdb9213bc61821185312335748bf2041917418345c2551500035a2e43106f5e09f4d9a0c38c134af03c392880b1a0b2c26ccd50481b8098d39911b662c5e0211826407b02a3525047a9380003785f0f233c71044aef4fa6cd061c609a5781e1c944058d059613666a8240dc04c69cc88db3166a4a08bc0422200c0c132022c9c8f65da714fd1460705257611e062474ec97c082604b614b2d25fcc30df36e484ef186084614c488717867d3605756e00c2b03e01810d758f32262fc810645d01046003b1746f4a889603424ca609545460d1700035a2e43106f146bb92615d3d45e52292c0662152208f5824acf00d735a49cf21245764f81b0fa0564f4e10fd5803d0151353dc095628cd5d23e48b1291844ec6283e,
  0x10340181e00b03a90024a9c29a1701c8530661407daf9004be8679a62d683ce5a2119aba40f88b13e9982baf638a890d92732c00f0af9b21b40986e98c17cabc339092040b07f90720260c378fb0c4bcc6f9b730c108c29892c682cd504834ebec12ac52924eccfaf53525041d8ba3068b8001ad172224218865f82bc1b00a1a40901a8b11a2330e604e08c034e7a0208a20ca8039034018a78ea03a90024a9c0b00407daf90b62d42100c07802ca685c07e1581c853066140012fa13e9982baf638a878afa0910e500679a62d683ce5a210762e8208c019aba4378fb03e22c8102c1fe41c312f320260ca493b33ebd4d49410006b45c88934ebec0301b57c075200495383ed7c8420180fd7c0cf34c5ad078411803357486f1f607c459020583fc838625e6404c180035a2e44315e13c0097d1151ec9283901427a714389170001b8430431f6be41891f4984752395d3d45e52292c066215221273c823d6092b3c035cd693e06c4915d93d38a3e94e04857c0692b1411904ec6292918433cd31353dc5ad079013065fcc31213bc61821185312095628cd5d21897998345c000d68b910c5784f00207ebe12615d3d45e52292c0662152208f5824acf00d735a49cf21291844915d93e06c0f80613b38210d250f20543dc8a8720284f4e287122e3e94e11e0621215f11d3b200c2981a00c5f020838016075349812d80f45c0cf34c4d4f716b41e0ec5d0411805fcc31213bc61821185312095628cd5d21bc7d81f116408160ff20e1897990130660d1700035a2e47a086146bdd790a31706702303c01666c760391660001d14833c7102baf609a71d129c543c6d0251a60906dd071ab4165881e15f5e8585399b313c098040564d87250d02b13a6f4a889603424ca602558a0a513895454000d68b935067d7a98c17cb206e02634e8246d9b21be6dcc304230a6242100c07e158012b70762e8208c03068b8001ad17215cafaf4,
  0x10c42a0081d50a2c1c0986b2161a4388a603a038020a51c004c3805001e0616d86d224154741d460a0458190737e14c720ee0523b4be0ab2e62c00f8b31fe191740a92e43c4cb0000c431c5a30609e74cf61d11cc4c01a05001e4cc7d0551be1816880c5a40380201360805c3d91806046ccc92f45a45d1600018e2a82910602075182ae13825e83590b1580785324e15e1d8368730321c0000c715475009b04006035688090d01846f90405a150079092f0144700ae03c2914c1d55b42b43a80b0c62acb98b003e000590b40a441808b033685893b0de04c088038db3640844a80035a3701212a24457d812a100ca90000b80720781a0fe6020c48fa4c23a91cae9ea2f29149603310a910939e411eb04959e01ae6b49f036248aec9e9c51f4a70242be034aa4020020aeadca08c8276314948c20061581f00c086bfc0385b2040b07f9070c4bcc66ae904ab14909de30c108c29892fe618809830823001d8ba19e6989a9ee2d683cc1a2e0006b45cb003f6718269485ec715120565fa6c9398700285801e1c944058d0587322a57cd91aa09067d7a8f6054368131a93243d4c78dd3182f9759a72803cc9b88603022c5f03b17437cdb986084614c482558a1bc7d8625e62257f18345c000d68b9086bfc0603f0ac10d7e0025f421c9b8f20543dc8a8720281c57e89f4cc15d7b1c54486c93996007857cd90da04c374c61634162f9579aa09069d7d99f5ea6a4a09492763d49c03b174104600df36e618211853120956286f1f619c849020583fc838625e6404c198345c000d68b9112bf9011ce09c5401c9cd16253c750340141600803715e16c5a8d20480f0058d11985342e0390a61180680257c114418331001254e01a00c3ec8b81d10e33cd316b41e72d1083b1743357481f116408160ff20e18979901306000d68b90ac1c57e8b1068028e604e06e2bce7a021a4090a80391a2330a78ea08c0342c01008a20c2d8b5,
  0x10ac108af0fa04ac600c08b2842249d9aa0905201c1a743c51cfd1c409a52d551c74fa6a5051b323e725131600781d00a9b652058c4b8791220912e15d62c57d8a8cd5503ed8981d11401952100058374db18408447d4083801661cc518130e40cc203d1762e8101411904ec628b717e21c5e0cf34c2e58009f4cc67d361bd2a22580d0932981dd148ff62460d17095454000d683a0ac1081fb170825fcfc17d3b25081b91c062514fb1213b0000a018023c5758b03828e7e8a493b3881344401839288045942354120d499217c084a5aaa182634e3a7d1bc098d9a0c34e8246d9b217ac400019e13c2186e15f62a7e8a3038388134a493b3928804401835412045a703526487a98f17c084a5aaa182634e3a7d1bc098d9a0c34e8246d9b22bc970ae9ea2580cc5eb100006b4cf09e0842189413a23c3707d0cc0484a98a00d08a20c248cd034018690241a22b81a2a103e220390140e245c238cf1fec4837b0e0003380381c1f6c4c8386261a0007fb1220818986800186c448086261a0005eb101fc18986800162c3c7d86261a00037b0e5a20317006152c1b17086b5c80454c9d55260643e11a0604656b10737e14c721c14383b8149a208e3b4ca0a52e0694c08f12fc308110b45ce31d860c520a2cc7f8645d045d161a14640003130d37e4194a0ee0523b47185001e14c708a603a294850551d01a0099d452a1b4879c252e2a80f0ad0ea1ac390106162bcba8b460c3c4cb0a92e42cc7f8645d0000310c76185dc8330515807855b0a0a6c24eab081663fc322e81525c857975168c180006218e04185a4e14e42c0c8700d4a5409004384a5c078740002c8638103a82ad85297154960e1a570be378598ff0c8ba00006202014d84a97154960e1a570a403c28b070be3e4980342667b42a8e81663fc322e825e8b400062150040eab080e20380206802604c3806b216061490a603a3b4718a51c02cc7f8645d01b489000,
  0x11862245e8400180fd8b96b41e2e58009f4cc67d361bd2a22580d0932982f5880ff62460d17095454000d683a0ac109909f128097ca30382fe5aca4968140070518b807802c1c8b916c080a5b1d1766287b99030c1086002130a6d85f98c3068b85eb100002e01d19e13c108440dd6407c4a303828097cbf96b2925a05b0201400705d8bb1462e01e00b072c78a5b1d1ee454390140e245c5cb0013e998cfa6c37a5444b01a126530448bd0800301fb170dec384aa2a0006b41d0560843ed8f881038c4c1a30100ca90679a6172c000f8880e4050389171fec4837b0e0006b47d83963c0846099317e63cd50481e80a8d39401e64dcd4a1f10c060e32aa1164f05eb100006784f0881ec52d8e80d092340228831f80ac0d0061f27100e8872740d83801427e70c399151ec0a87a98f17c084238cc18264c68024354120698af03e208d39401e64dc1b00a35287c4301806a2c4e32aa1164f0e604e2940e0e7a0228e7c4a803928097cbf96b2925a0a78ea29a1701985016c0805001c0b0040010021762ec518b80b62d403855078c6c12b1819e698e5a21172c004fa6633e9b0de95112c0684994c00a15c448bd27a318a18c90800301fb170dec385eb1012a8a8001ad0741582115e1b83e98e2b027e8dc7a02a246788799c12749707b9392bac58450182827c44393a28c0e0a5b1a292c64c09871740805b8b919aaa08fa8107002c5cb000dec387fb120006b41d09e084220a115e1b83e81203c636104be9f72fe5aca0037140070a29f31465a40009e284600a5b1a4b85754f13b5162f58806261a000d68422bc3707d02423c330a4b195123d4c7849538489390be0423355411f502304c983d1706a8240a256869d0f1473f4710269c74fa6a5051b323e725131600781d00a9b652058c4b8791225ad078b960027d3319f4d86f4a889603424ca608917a4ac6193d18c1000603f62e2f5880ff6241dd14895454000d683a,
  0x1042304c99aa09069ca00f326e219961a943e719551c93f86c95a14a07051d938356460954815f6446dc5002a010484ed9c543009c4d9800826682317f2d6524b419d1da53c750a0038160080a317016c5a97d30a0f0058b60400e55213f18e2ec6088b17c01c2c04264227d3319f4d833cd316b41e72d109bd2a22580d0932982e58006f61c2f58802944e3fd89095454000d683a0accb93700400406c400030a01898680035a158031c8066cb53500400406c400030a00c805037648075200cd476125959593e85019504117a2200c0fb5f233cd316b41e01c2c08b17c4fc639213b66002097d30a2d8100bb1822e58006261a1bd8700035a2782197e2bc0901a1b310ccb01d95b3d25752112a0664a4ef9226503314e16b41e4b46213f18e000d68431f456024b2b3be4a1241226503314e0486480d805033652075930cf34c5ad0780035a2789f17e2405781203410c3e8201406549580d8800061403130d0006b44f15e048218a003365278c9e0362480c89d9c424e6887c02b198a707e8d00005a89f0fa244125941df2440c89424824a78c9e036276710939a21f00ac6629c1fa3402432403ac981b00a066c94208bd1100607daf92827c44393a19e698b5a0f1162f89f8c724276cc00412fa6145b0201763045cb000dec38001ad13c10cbf15e0480d0a3b274a84a52a96b41e1bd8700035a5f89002410c5002001d64c9580d8800061404393a2827c43130d0006b44f15e04851c19b2501a11c660451063401201a00c34c5781f104000670480380dd920392a2808a685c39c1380100239a2c4028510007280314e06ac8ca09a80902200c1ab44021c9d1c809a5195a1c74fa6cd061a741267d360003780e82b08a144710afb224e409181123512725100495386a8240cd55047cee9a93243d4c783d170610210be0422895a18736e304c69472743781308662a6cd061a741236cd915e638375900fb63e4f46312b,
  0x1366cd4b49cc2280bc889d031217cbe98516c0805d8bb07802c1c8b3172c00458be25a3107ab3327e31c248cd1a4090688ae19e6980e8810680281b8b239c138e6a0129cacce5a21066140012b70accb837b0e3068b83ba29186c448ba2c2268cc001ad07410ce433a0805e50397b56a5681d9593e85001b9433f05f8209813b6574ec12d188514650002f810cbb082242ce4269c744a7150f1b4094698241b741c6ad058003906c8d416367077c912762500cc959e92b40ecac9f42800dca19f82fc104c09db2ba760903321ba6305f2af34e824af03c0449dc968c428a328b0a730dec38001ad2f810cd90890cc090b13373be4893b1280664acf495a076564fa14006e50cfc17e082604ed95d3b00893b9206640959a1634166a8241a9324374c60be042304c80f605469ca00f326e4b4621451942f58800035a5f0218f436421d9b1fb38c134a432f38a8900003a0ae720d9b350805e50397b56a5681d9593e820c9614006e2380c9433f05dc9408d2445f82087a02c245219813b6574ec07d24c4819916607a6cc8f9652321d00a87f1281e448969398450179113a04b4621451941dd14913466000d697c0866985f82566820c0d0060880340f88808e33c390141f4ac0389140dec380001c0904f87ab3304c37cdb8db1a86182104a01c614ee84d1b04781891d66220c9608e0325dc9408d2441e80b0914861f49316607a5948c87402a1fc4a07912213c4702466058d059aa0906a4c90dd3185a4e611405e444e818345c1dd14913466000d692c34c480d90bf664100bc8db2f6ad42600e2b2758258d70004b0271761044759883123e7748e8d73081082500e30e6dc278d61bc0986d9b209a234af03c0449dcb0a733068b800120364370b1024660274cf2f6054020e2a2404e27814a270000e82b948366cbd241413e84a4ef958656489940cc538121920360140cd968fb22e074438700281cc8a8f60543d4c78be,
  0x10accb8679a62d683c5eb100c4c34001ad074725a01342eca348fa8c10005c6e0262ba7a8429331b66c8960331064bcaf29025277c6b239048a389123727c0d89d9c11e40a87ab3c1ee6406f98d21671cbe98516c0805d8bb172c00958c327a318a18c908003021b3b07e15866a3b1f6cf80e881092334690241a22b81a00a06e2c8e704e39a804a72b339688419850004adc679a62d683cdba262900e0a396713c0705096e338118cfa1a3363b0518b807802c1c8b30accb8a59fc17ac40001ad07472460b3f00c07c4401b1061c80a04401a1c48b84719e1bd870000381207db3e4e03351d96b41e124668d2048344570340140dc591ce09c7350094e56672d108330a033cd312b186100060436760fc2b00256e159970bd620000d683a34c3d04591e1b83e99e8261baa34bb9341b66c88fa8c10005caf2902ba7a8429331064bc1228e2580cc6b239276788949df2448dc66a3b1f633c2300d08a20c0d00603e2203901427cccc3891421671cb5a0f2fa6145b0201762ec5cb0003a204248cd1a4090688ae0680281b8b239c138e6a0129cacce5a21066140679a625630ca18c908003021b3b07e158012b736e898a403828e59c4f01c1425b8ce04633e868cd8ec1462e01e00b0722cc2b32e2967f05eb100dec38001ad0747246f0f56780845f992182640d40481ec0a8d39401e64dc430181124eca403828e59c4f01c1425b8ce046356880cfa1a2967f0e433a1eaccc9f8c71162f8cd8ec1462e01e00b0722cc0e881092334690241a22b81a00a06e2c8e704e39a804a72b339688419850004adc2b32e19e6985eb100006b41d043676824af03c34cabcb09b317e6306e0261be6dc6d8d430c1082500e30a774268d823c0c490b3923acc44192c11c064bb92811a4883d01612290c3e9262cc0f4b29190e80543f8940f22442788e048cdcb1b380ce4186302218a6608c030236754c6043352504c593e11006043b36,
  0x1000070240422543307b12268c25c1223d2c40f0af9b21b40986ea8d2ee4d0ad03b23ea30400172ba7a8429331064bc960331ac8e49d9e225277c912372c28289f3333501207a02a2b27d0d39401e64dca003710c060a29f31164f0859c72fa6145b0201762ec1e00b0722cc5cb001122f4958c32863242000c086cec1f85619a8ec7db3e03a204248cd1a4090688ae0680281b8b239c138e6a0129cacce5a21066140012b70accb8679a62d683c6f98d1ee640d59931800845fb4417ac40001ad07452da2a770469d812b422467889d03627e70c7b02a1e64dc430181164f0a5038292d04b1b383526487a98f1ba630448bd25630c9e8c60800301f856004adcd9b35392d00a3b43086cec5b0201762ec5cb001462e01e00b0722cc2b32e0006b41d0bf6885acbf25f140070a09f113e59c000a216e108a3b4366469ca01213b02180c12d2665714608b2722113891e4e43d8151233c43cce09353dc5f4c28b60402ec5d83c0160e4598b96002245e92b18650c6484001810d9d83f0ac0095b9b366a725a005665c3d4c788e0322349107a02c1fc4a0914861f49316607a5948c87402a1e448969398450179113a044d19877452000d683a17e0949db426644b4f51213b05714611e4e4091459233c44e81b13f3863d8150f326e2180c08b2846a8241a743c710269c73f65f4c28b60402ec5d83c0160e4598b96002245e92b1864f463143192100060436760fc2b0fb67c124668d2048344570cf34c074408340140dc591ce09c7350094e56672d108330a00095b9b366a725a005665c3d4c79a93241898680035a0e85f949682a389da8b04aa40afa0934c120d499217c08460b3f2900e0a396713c0705096e338118dba26356880cfa1a2967f0cd8ec1462e0be98516c0805d8bb07802c1c8b3172c002000c086cec1f85619a8ec7db3e03a204248cd1a4090688ae0680281b8b239c138e6a0129cacce5a21066140012b7,
  0x10ee8a4001ad2544b47d0cc1b83d0430256a69c0d3a0923ed2c450182bcd3ca19f21124ec5cb00086310ae9ea17ac40001ad2544b47d0cc1b83d043025292d480604117a0fda817d2d42780e088030514f98a32d222c9e0b96002845b83a68e000d684210c52da88412fe7e0a103730261c5d0202823205b8bf0002e0a217c07ed40a11aa6922280c1c73f62249d80010c094af14969e9f4cf96f38c1345101c38a7e84f967000280d91c828ed381b9433f0514f997e0825281c17d2d451cb389e03828cb799e4fa6cc8f9493f61d00a9c66921e4488244b857cd90da04c47cee8dd36c61021187314604c38ba040504640b717e0f8060416986acc98df31a2e5800a116e0e9a3843188574f507745260d1700035a4e8968fa1985d860b4d07051cb394b2782780e08a03028cb78872806793e9a60906cc8f9a943e1d00a9c66921e4488244b847da594969457cd90da04c375a41431922245e8b96002845b83a68e10c6215d3d437cc69ab3261dd1480035a4e8968fa1985d8608416980805d98a16e614c30422f8a30c29dd3068b8000b82b85088fb4b3142e8101860842dcc29853ba5f14711e632095a49c73f62e58018345c2f58800035a4e8210fa1986a8208dc2bc525a521e388134d3048392898d4a0a36ca40b003c2c625c001aa2bc71812b490402dcc28bb3145f1461860844794698536c60d17000170570bb1421bad20130dd51a36cd91772685781e11f5182000b96312e574f508526620c9782451c4b0198d64724ecf11293be489a31614146a0241a743c710269c73f65201c14b68a6acc98f732037cc68c00422fda2147686725a00cd4763ed9f1431924ac6184001810d9d84919a348120d115c074408340145f4c28371642d8101ce09c2ec5d8a31700fc2b0330a07350083c0160095b94e5660e45985665c33cd310b38e5ad079cb4422e5800bd620000d683a68e0a8799c11eaccc9d23827e8dc7db3e,
  0x117407dbd2780c4c340012235a1087a1b21f4330950883180cdbca750c4c340018c35a108661a61f43d0be0882784a85d9b2066de1380bd620000d68422543e86611e1e8370d308b6ee9bc5eb10000518d68421703e86617c07e699bb26e0c4c340005635a008e401a00add53586261a000d680239066c4f01a00add13506261a000d680213c6cc43005034dcd3486261a000d684017228c0eb724ce189868003926b42b0336e29943130d0006b4e48860ac0080d3704c6189868001ec5a82117e2b42e80fb6f4c418986800354630438336dc9783130d000008bf90a2d45007b0421741300d1206da9583130d0006b44309e004090a015e034db12a86f61c000b50860804a40eb6b4a81bd8700035a218201402505f81212003ada92986f61c000d6940080570121202fc2180eb694801bd870002d43e86601d6d08fc7fb120006b41203c1f4108a009e1984e8af01f6ce11cd0a32000690d136608863d17800324641b28423068b800186308d901a12f45a000991306c60c08ba2c0004688c36205e44d19800228441b082c1fec4800102200d80140e7456000750e86be08861b110003106335e0422f58800017c301ae81f162c3c000b2168d700d0954540004b0926b60543ba290001e03a35a0281bd870000e01c9ac80905a8a00003005cd600402944e000150266ae2b868024068a94698cd00e1542423b078aa06635519e698b5a0f074d1c7fb120006b49d12a1ec48c7d3560180fc2b04151c0094d9480705f4b51472ce279aa0256a652da888726e3c8150f531e374c60be042305a69772682000b88325e3591c90b38e10c620852664b0199293be2f58806261a000d693a2543d8918fa198d558a11f50267cb783d1702880e0b96002845b83a68e10c6212c066000d693a2544a07d0cc1b82181209e6a8d24afb1538e9f4d5a2033e868e434e13e59ca3038292d48d991f0e80543c8911422dc1d347296d44218c4,
  0x173610c2c18d0c20c8050370a4335c983d0aa3edcd0f52281c1ac873110079c800654a0e9a380035a0d09539c07051cb3949276279aa088030095a994b6a221c5e03e018104630dd3184f01b0be6ba4fce18c132022c9c92c0663d9ab1293be4891c0430b0335c983d0aa3edcd0f52281c1ac873110079c800654a0e9a380035a0d09513a736a9403b9006ae640f8880e4d643891719e6981d3470006b47db9a19a3481204867c3445701d102000670fb06ae65808ff6240005c03903c0d1cc2f90dec380004310c3edcbab00dec38000fa1ea4f9cb2af0dec380006634c2245f3955521898680035a1000101a0ac50002b945503fd8900035a3e81e0cd726a907fb120002e01c806724a883130d0006b4a502413c018af140066e45508ff6240000f007068e415006261a000d695e084218a48241983e8011c971ea7c5eb100006b47d13a04810866149282e394f0bd620000d68fa2924e821024198478aeb8d53a189868003926b41e03600ae314d86261a000d68fa13e090210cc004525c5a8f0c4c34001ad19827c7d02429201dc528e17ac40001ad0845f07d02427433020949712a2c3130d0006b4a48fa0840909db885141898680033c278d68420900f0e405703ee1d448bd6200001e0f435a108919b21f42e0e413c2542782419e110e194406261a000d684207e330d309e0782200fb8550e18986800390678211ad2a00cdc22860c4c34000333906b4a8005706a143130d000678e41ad0846301981f704a103130d00073ce6b815061898680035a008e403c0842785c1b303e069c02820c4c34001ad28e0084f1b3034dfd4006261a0004f1ad3906781e0420902e07a0fa2546c8c60336fc9f85eb100006b49189e0781085c0481e83e8e412a3646788f08b6fa9f05eb100006b4cf11e0843d07d0cc2546c8e404b116df13d8bd620000d68f433c108100fa1984a8d911e39013445b7b4f2189868002d41088f8f6,
  0x10865f4c29a928262c9f1492766242f8b60402200c002004514650bb18222c5f0070b02e5800050a82845b83a68e67dd100035a21821ba406e50cfc1413e25f820946070604b614b2d2000a21482f828dd1a092bc0f0d33952c26cc5f98c1b80986f9b71b6350c3364094038c29dd09a3608f03123acc490b391064b0470192ee4a0469220f405848a430fa498b303d2ca4643a35a0fe2503c89109e238123370ce4186335e18a6608c362236754b1b3831810cd49413164f8c485f1100600100225a310458be00e160213a12fa5a8d989e13c070133573928685196f056274028541422dc1d3472d27308a361222740001ad10c67dd13562767889134625630c2000c07edd8d3a1e1ee4e4e204d114060e39fb1124eca4038296d445cb0003a20466a3b092334690241a22b81a3a019e6987db9a2d683ce4a1a28e59cbe96a13c0705196f1422dc1d3470006b44319f084e85bb1a743c5f4b51c409a2780e1c943428cb799e73e71cfd94807051dce94b6a221c5e03e0181046192a738335c98430b00f42a80654a2e5800a116e0e9a38fb734000d68347405a8be37613cc54d3a092bca401239e36e898e43842a21781900a06e14866b9307a1547db9a10e2f06e9b6308d90c398a1740805b8bf07c030208c3254e702185800ca941d347172c00a3b9d0006b41a19e73ec544fb8b2bc97066b9307a1547db9a0061401900a06e1489d8c51ba6d8aeb1623e774c236430e628c09871740805b8bf172c00a08c82900e0a3b9d296d44438bc07c030208c3254e702185800ca941d3470006b41a19e048e79b602552057d8a9b744c67cb79c869c2880e1b36fe27cb38a116e00c2801b1000c8050370a421c5e141190374db1846c861cc50ba0402dc5f83e0181046192a73810c2c00654a0e9a38b9600000d683428ee744e99e7040a9ab9c944009c4f1aa6dc6c9bc88603022c9c88917a3d81504001848cf10f33820fc6293a,
  0x168e3edcd03f17851c9d1a7280219d580035a109d6b3225a7a8909d836647cae34b0e8d688f2720f22445cb0034e500a18c917cd74609902467889d03627e70c7b3a925630c9e8c60800301f8bc10ceac001ad084095d634e36647ce4a260e8d68db2900f22441225c276314afb1528c0e01f00c1ba6d8aeb162924ec208bd308d908fa81110060c398a3025b01e8b8116ea05d020144070a09f716e6144f96a2f8ea8a5b51086e90cfba2172c00508b7074d1c66a3b092334690241a22b81a3a019e6987db9a2d683c001ad10ceada495f412091c59c73f6699bb14807051cb389e750504640030ac0f8060411864a9d49ab2843dc9c88a030225d28b96003351d84919a348120d115c0d1d00cf34c3edcd16b41e52da8843748000d68862f8ea9ab12268c074408cd476124668d20483445703474033cd30fb7345ad0793b74c000d68421ec4a9d488e09c03812234096368c33642eca34c29b609a3546e3a72bac587db9a092334690241a22b81a3a019e6989dba61ee4e421ba43025b08fa8107a2e05101c1422dc1d347172c00001ad10c22c4f14075047cd927d0e8d68e33490f22441225c2bec5466a3b092334690241a22b81a3a019e6987db9a2d683ccfba23565089dba61ee4e421ba423ea041e8b8144070508b7074d1c5cb000006b44308b13c5706e3a71864a9a304001848cf103f18a074408cd476124668d20483445703474033cd30fb7345ad0780035a1087b13b74cd38d991f3928983a35a36ca403c891048970afb151ba6d8c236423ea04c398a07a154ae9f61740800300213e59ca23502763145b8bf006158a303807c030a493b0822f45cb0000a150508b7074d1c66a3b092334690241a22b81a3a019e6987db9a2d683ccfba2296d4421ba40006b44317c112e959c1c93f85899b8256682f9ca9b344869d0f1c45e46702314a07066cb69472ce2780e0a374619c830c66bc314cc1186c446cea98c,
  0x126a5dc940211242080b87a02c2149687f2480001215e1001f06e09177008c669a2192674930322140b8929ad21a6a8001221944386bbb75942880e0b872427c5b0070b00002199e34c5805003976cec81c00b2a23ac1e8b50b40402cbb01f6ed01dbb313e5b42b8ec334118cea192927ece304d392880d50483526487a98f00e160e2a2433e274de8a3054d5c1389e00010cd99a617eed4150f722a3cc9b8726b2219cb87122e000218f41f6ed0c297c7462d8100a20382e45d0a116e2ec609451940002194813c0edd984b376858dc94f2e40fc4935b2ea8504b94e360124d7bb1396800b89fd2980e4a785d06a144809830080085c39200614cd6bae000018de0fa2a00e5d902b1fa4607c8ce0e4d642200d0923343888708e21069024038018678ad036af01900a06e2c8e704e39a888689a703e22c813600003e801100068728d7bb10563f48c0f919c1c9ac84401a1246687110e11c420d2048070030cf15a07c4583201406d5e1026c00dc591010b473827035646010011cb40000c2e14c072544ff97407e73511173426344d39ae0926c4a70966b65c50a89329e6e0259bb1e053c751ad75c000031bc1f4165d8049362538d7a1312cd6cb903f2e28544994f2ea7fcdc04b2a00e4dd8f029e3a82c0100b62d41e00b0762dc5001c146e8cbe98529a1705b020072e48010021723000285700e1605d8c128a328d6bae00010cde1480ac27820baf2da2780e19a08c28dd199d432524fd9c609a725101aa09067c4e9a93240a9ab8be6ba7151202713c304c81b266c3d81517d30a3d5998b60405146513f18e2ec6084275a69ca00f326e219d584919a348120d115c074408347402845b83a68e2e5800cf34c000d6bae08c66cb699f13a6757909e0380a9ab8a32d27151202713c5281c1b24ee525c402575808d3b1634166a8241233c46a4c90dd3184e81b0be6ba4fce18c13203d9d493d18c4ac618400182845b83a,
  0x111eee4883611aeedc8f3ba2727c08a9d221e724729bd360124d7bbf13cef4be9f72800dca19f219666ca40381f4e58a59fc1e80a8e404d28e4e87993738e87c4301835012044b9535664c7b9900ce40c6035d17eed4038581162f89f8c728a328e2a242d246c3c35a0ea47c4093124677cd6bae00010c121b3252699e00e92980e42b2662a2808a785d076150e704e008008e58b0006140193bc09234cb703e2d668c6402319a67c873be39a888b6a101a269ccf89d054d5c1389e19666c000060486cc948fb2845f04f9af77e0583d9280fa498bb0402cc0f4bda082ca6e0ae28c1c009c8f3bb1ca5143f924120064469462f24d447bb92680d4410172726c4429301b00946a9a92140b86bbb72d246c3c35a0ea47c4093124677c719bc21a7209b9ef000090d9929194508be1af21cef80c891776234a317926a23ddc93406a2080b939362214980d804a354d490a05c35ddb90f33e330118c93465a81f16f1a6121de16d4204dcf790d39038cde0d134e6b8249b17740cc280020040142a11f5020e8058b95940f45c0a203801c2c08126248cef8cb3363e9cb0f40543cc9b8f73204fc6383976c284b414807052cfe1c809a71d0f9c544851c9d086030225ca86720622c5f1614146a0241ab326301ae8bf76a67c4e82a6ae09c4f1ad75c000218243664a4d309e77a2bc6902406c028678cb06a2042200d038cf8238cf0003ec190d0090ef10417a080571469772501e80b0dc7701f49316607a594dc0e004e394a287f24857d061692361e1ad07523e000121b310047871178122eed0417a0805714697926a5dc9408202e1e80b0dc7702149687f2482400c88f77235ddb88d286380138e33721f49316607a594e51106c24e4f81153a443ce48e537a57d061692361e1ad07523e204989233be000121b32523288f1b17740946a9af1b24c09a03510805c9b9471064b00008027035847bb91b81391a97a08008803979,
  0x131a301ae8bf31e3d1da0000860907d9af794d683c91b0ea23cb403d04001cb392604624c000242c81f5e48261b63506ea8d23ea302500e2ba820278dc09a234bd04004401cbb928042248000241bc5e0be1420f6f205c03c0162880e03976c284b414807052d5514727471d0f9a80906acc98c06ba2fcc78f476869ca008672e000219601f66781d09e78ee481c00b172b281e8b833e9b0512b437a85cba03f2e27f42b8e92980e4a8a0229e1741d85439c138020023962c00185000e160b0a73366f14a393a34e500b9a1339a8880004304821cd783378c9984f01c0ae3a4518b82980e41e00b2a2808a785d076150e704e008008e58b0006140193bc09234cb703e39a888b6a101a269cd7049362f10b59a3072ed8640231425a06c9ae19a688a403824c0c8a59fc246788e404d19666c9d03638e87cb0a0a1f4e589e9c23501207a02a24a7804193235664c7b9902540cc6035d252f005fbb534e500a393a1e64dc433c32d246ccf89d0f0d681535738a8903a91f04e2780385825a3109f8c735aeb8000430486cde2943118064700271224b4719b911eee4420172cc0f44092e2ca7286a025220d846bbb72727c08a9d221e724729bd0005a0410ca244360d8bc41d6541d905a0200e00585765e0edd989f2d45f1d183d1702897919c08c66de1149276165d80880303edcb8070b022c5f1451947151219f13a6f45182a6ae09c4f0000866cc433c37640e0059511d60f45a83b7661680809f2da15c760597603edcb8070b05249d88803022c5f0000866f04319b784100bc9352ee4a0410170f40584292d0fe490bda08120064ae03b11eee4ad9d71aeedc8f3ba1024c4919df2b27a0879c92727c03e92611a50c700271c66e4b303d2ca7288836122a748b491b0f0d683a91f1ca6f4000243664a4d88ca782100bc9352ee4a0410170f40584292d0fe4904801911a50c700271c66e43e9262cc0f4bda082ca728ae28c,
  0x12c4cc0d49921ba630038581162f8d9bc51f6f44000430484801d0bf7ac28c15357378f081389b00010c4319b7aa0946c9ae1aa6a4930322140b8929a121a678653d324677c940332564c86b92f25a310879c900010c7d1b1106f50010030a00142d032014401b003515c40c458d00480dd9201e00c33c6581b106110068471a45b01f01d6d01259416b346320118cd344498191253c64f01b13b7a401c2c0f572c4fc638d33505bd088000863e8d8922194f4c010030a00142d032014401b003515c40c458d00480dd9201e00c33c6581b106110068471a45b01f16b346074438c80461c1ac8cd3381246807322a3f0158f60543e4e20f338234cd416f422000030fa1e86c46513b7a4234263cb04401cbb9280422483d0160fe4904801911af40413cf11eee440bce0faf24b29ca220d846bbb72727c08a9d221e724729bd360124d7bca1be6346035d2467885f98f2740d87a3b427a7146599b25a3109f8c735aeb8000430483ede883d2ce6e4b49271c409c3f0161c250c3d922000390b207c11af40939687881f80b0d92601ec9108402e231e69393e035ddb90f392000651223621f04008279e0c8929e024e6b8950331b0094949311aa4b80012c24435840bce0322449688f7722100b80027035846082100f341912735c494f00d804a4a8198d525c4a4f408002e5615a88526c000961221ac208bdbcc51a3701311f3ae36c6a15a0761280715d41013c6e1593d05e8201280665e49a92b264000960de2ec13041bcb04c375468db1a847ceb84a01c5681d95d41013c6e04d11a5e82002200e5dc940211241e80b07d792594dc0e004e394a287f2482400c97926a234a308f7722080b93406a564f40812624e4d88852604a0198d804a4acf00d53524901910a05c35ddb92734443ccf8cc046324d196a07c5bc698487780cde316d4204dcf790d39038cde0d134e4b4620cb336219cb9233c44e81b13d38a4fc638df,
  0x17be20df01ad75c000218fa242f841e96937459c930e404e1f00b0e3378384a187b2446b82488c7b86c5ea07f1285948c8746b41e4488247be6b5d70000863e841be002c1ec9107f254231ee17a0802099c9771b41280707d126134468224ee58d059aa0906a5ef1a77ba5e50395a076564fa14006e50cfc17e0825f4c28b60402e4c49846c861cef1813b6574ec04f1b2481ed8f572c3ede89b378a22c5f0bb1824fc63945194000218247be0a87b9901e64dc6035d10c0605f9921125040008a1e86a5ef3d810e5001cb92172624c236430e778903db00e1600004304869dee82b1f27107e99c2740d86602327a78c659a1192674920322140b8939ae21e6ac6c0251aa6bc9a03526e7bc869c824677c9c94835c12494033120064d8bd42564c86b92f11e4b0968c427e31cd6bae00010c7d08c106f71d91bd1e25447585a0201647699c08c67d0d1c867015c599620780e1ec15f412699ca867212409b00bf7ac4042d03b0a8010011a928200dec99b7aa2200c0877b401c2c08b17c585399b378a3d5cb0fb7a24fc63800086090903db4166a8241626606a4c90dd3182f9ae8c13203d8151a72803cc9b8000486c87a12010ef69980dd31858d058be72a6a8241a77b019c830c66bc314cc1186c446cea98c0866a4a098b27c2200c08b17c6cde28390a66242f8000860909000310cf640583d1700edd98a25e427cb399c08c5181c19f43452cfe1c86705881e1c543c57d049614e66cde299b7aa5249d9a92822200c08b17c00021824070218d3bd87640e0059bd1e25447583d170168080a25e4164768575ec6702319f4347219c1a92825249d96207866dea8880307150f15f41221ca01a65622fdeb1026c04042d03b0a801c2c08b17c585399b378a3ede880008609090048038015ebbb207002cde8f12a23ac1e8b80b4040512f20b23b4ce046336f542baf62924ec4401838a8784394033e868d3048390ce0d5a0b,
  0x1048f7c6f98d35664c6035d17ef90d6bae00010cd33e82603601288402e354d488179c428170d776e43ccf8cc046324d196a07c5bc698487780cdf316d420434e40d134e32ccd8fa72c48cf113a06c4f4e10f47bc22c5f13f18e20de59771b41280704f11c1346a8dc04c36cd915e0785850516312e091ef8df31a301ae8bf7c84b4620000866a4d7be74cc279e399f4d86f50b97407e5c4fe8571d25301c95140453c2e83b0a87382700400472c580030a001c2c1614143e9cb0f47bc22c5f13f18e5cd099cd444000219a935e0cdf32172e80fcde2b42e27f42b8e92980e4a8a0229e1741d85439c138020023962c001850064ef0248d32dc0f85196939a888b9a132da840689a72d668ca526835c1246402308230cd89c919a67c9503321cedca09f42527a06b3cc2b0ad40385836647c3a35a0f2244a393a10c06044b950ce40c6599b1f4e58919e22740d89e9c21e8f78458be27e31c41bcb2ee3682500e09e238268d51b80986d9b22bc0f0b0a0a350120d59932c625c123df1be6346035d17ef90968c435aeb80004334c5edf28191224b44792310805c3e0161024d03d9282eccc48e03123ef8c46be2242f8441be01f6ed07a98f1ba630968c409e2383f894048f7c0004317ef90130df36e36c6a1866c8128071853ba1346c00009c3708fbe333c329e990c05c48cd610b352350128d73604d81a9393e043ce49b00926bcde0e204e394dd16807a3649816724c2100b87c02c4d4a30e12862049587b2441fc4a1652321d1ad079122091ef8837c06b5d70000863e846be23523501290a05c35cd810d33c4d81a8ca7a64e4f810f3926c0249af378388138e53744d4a30e12865a01e88c03259c9308f2461f00b0d92602449687b2502100b97667248cef8812624a01992b3d25681d9593e85001b9433f05f82097d30a2d8100b9312611b21873bc604ed95d3b02ec6092d1885146507f1285948c8746b41e448824,
  0x13502089603f2ec575f904633a3b4cd89b0b0040133570b63c4158a3378fc02baf60762e8000fa3885205c99e7e2ec81c00b2a23ac1e8b50b40402cbb00762e80385b204d80809830003e85c856378fc1d90380165447583d16a168080597606f45182a6ae09c4d99a08c15d7b19f7dc01c2d9026c0404c183b174094470b80406757904e6622ecc38a32d84701898062c57d049c543c2dc5f9213b0524f914206e514fb1411900007d1a73502089603f2ec5748f3ef07858d9c1614e66cc4f0266ae7250d02b13a000af1a804867df73eb1eae589fbec1465bc2d8ee33c9f48f8d836647c2600e3928983a35a2b2818258da38cd24db290292d3c3c89109e238bb040048f24bc9290f8f3c42017102f38bdbcc1aeedc879c92de844b29ca220d848a9d210e500afa090003e8d89a7354208960ca244fb46604601a3401204910a33c5681e7300c805035162730271cb4005301c94f1d45442f0370a41600800672415c598380160f45d83b16e2e8100a069c2dda194607052c9e08a0302e46008917a1000603f184114671284883e0159273c83f4e30d335073d118437d20007d1b110c358429483906c82d0a227efb0150f33823dc9c93a06c2280c13d18c2245e8400180fdf50437d20007d16e10c4b0651221ac214ac11e1e84f9f580603e22c0d883204d802200d20260c238d2170080b603e03ada024b2817661cb59a3300c58640232b80ec669a22b67a4932442540cca08c82523085b8bf0003e8b712c1944886b0852b04789f03f7d40644892d11e48c420170f8058409340f64a0bb3312380c48fbe31ba6cc46be2242f8441be02c00f07db972be8244394034cfa0b18970fe2502788e048f7c968c400010df4bce1aeedc403cf21e724d804935ef9c3e9292f0100bdbe5106f2cbb8da094038268d52467886e02619666c9d0361b66c87d39627a708af03c1e8f78b0a0a350120458be25a3109f8c709e238b1897,
  0x13c8334d10437d20007d12a1ec48893bfc5024798b09f2d4604c383d1765f1a80ba0402e5f89493e45081b941190514fb00033c7105b0fa2ba0fdfda8123cc584f96a30261c1e8bb2f8d405d020172fc4cfbee04a2503f0160fa48c4701911a518a49f22680d4a103726e6c0a29f61ac9104892d2b80ec420172b2818409340f64a0bb3f92823205b8bf07c030ad9e908230c939a22540cc6602325277c649a0244fb49c9f02be824e2a1e086fa4000fa36269cd41aa1044b0653fa08c6747699b136160080266ae16c7882b1466f1f80571660e00583d1702880e09f2d45f1461433e4284b41487e20ec5d0b80402ecc51866c8614ee91e0624846c84e7f0375fb8257ec67dfa11d3ac5601d95d7e4594e51106c2454e915f4127150f15b3d2114670f80563f4ce0cc046324d00b717e0f8060411864a8199293be489f68437d20007d1b134e6a0d5082258328bb3f946a089fa8002c8578bb0241b8139fc04633a3b4cd89b0b0040133570b63c4158a3378fc02b8b307002c1e8b81440704f96a2f8a30a19f21425a0a43f10762e85c020176628c336423ca34c29b60003e8e20b62ec570cf0dd7ee47cd927d0e8d68e33490f22440015e35467812bf60805ec951791b61f80b04c01c1ec4904b1180800387d792000b217609c088123f56a0514f997d2d45281c09e03851da70a116e0e8058397e65442f0370a4018010050b4401b01033080f45d8ba0402e4c49846c861cef12006247df18dd3665801e1b313c525a796312e13c470266ae091f71c943428cb785b1dc0ac4e88728057d048030ac2dc5f80036269cd403f088470cfbf41983401204601a33c5684910a0c80501e7300d4589cc09c72d0014c07253c7505802015c598d335073d118003621102d0b806c5401cbf33665801e0dc7c658c4b84f11c091f719e7e22e0100bb314619b21853ba479f79493e45081b9453ec57d049c543c2dc5f9411900007d1a7,
  0x107e5301c97342653c751ae0925d50b8580206c5f99bc55615c598380160ec5b8a080a28cb785b1dc5249d9411906cc8f8746b41e44883d1760dc291510bc018010050b4401b01033082e8100b717e00c2b03e0181045e9ad75c10df4800114224129c8170110cfc066a0514f997d2d45281c09e03851da71492760f80604117a10df4800112720d90b81442820282b1f6c4c7c8ce19e32c000fc03801c22c043fa5c01f94c0725cd0994f1d46b82497542e160081b17e66f15585716616c770380166793e83b16e718268a069c714fd14607052cf99510bc0dc2914406e018011433ea0142d15a076401b015d3d440cc203d1764b0198ba040504641291842dc5f8030ac0f80604117a2200c14969e21e0108b8023dce193e06c4ece204519c4acf013d3c6725131b65206cc8f8746b41e4489a94145801e16312e6b5d70437d20009295e2b00945c0f9806d746099317e63cd50481e80a8d39401e64dc001a81ec21e012132e40fcd70492e27f4d8bf32980e4a78ea2ea85ca885e06e1482c0103789b0033920ae2cc1c00b07a2ec1d8b71740805034e16ed0ca30382927ec5196f0b63b8e334933cfd8d59422964f0e4a2636ca40d991f0e8d683c89135aeb821be9000578128b808822e00b4f048ffc8799f198ff46b9ad2480c893bfc1ba6d80e88a2900e0c2364200d80a39f124677cc398a206610a593c1ee4e4a00372500cc5d020114060a18c925630c5c8c01122f42000c07efeca29f625a7a84394038a87821be90005784019e34e2d87d15d8006e0b23c91c009c3e3b81ca5144801911a5189a03511eee49c9b11b00946a9a92140b89b9ef21a720719bc35c124d8bfe35aeb80015e1003706b10e048ffc0c891770235e807d792594e508f772441b09393e0454e90e537a000af0801b8358121b17fca70b59a3090d18640231966849203224eff021be90003e8950f6244070663fd0543cce08f572c4e91c13f,
  0x133efb812a9036f02cd49412bf0284401810e2f01f00c082300d6bae086fa4000b9114370d9c0e0805dd0317926a5ec6e1580762080b84e7c656ceb88125c478188d404a475238d9356574f510e05c4b01988548842cce92b3c035cd68c80464915d97f30c4a461141190484ef1866c8614c48cb33649cf213e06c4f4e293b18a0f80604118010df48001723707d90c1990341c94d3fa5447597007e1680817342c164781ba0966e4a78926b65d50a09729c000a70563786c6063eb1966788602e2466b0859a91a80946b9b026c0d4b7a112727c0879c9360124d79bc1c409c9a9461c250c729ba118064b403d1b24c04892d2ce4984792310805c3e0161064c8409340f64a0950332ecab8969ea098038ae2472b2758258d42380c46d02623ef8c7d9c51ba6cc9e0362c00f09fc080fe2502788e049024b29190e8d68b1a0e0f2484bf9862523089d8c52823206f9b7242778c336430a6247a9382bf0284401810e2f01f00c082300d6bae086fa4000b91146de0598c17ce546e02634e8246d9b20ce4248136020260c6f9b730cd90c29890002e44495f814824d33952bc0f05f98c2c29cc6e3300ce4248136020260c909de30cd90c29892c6838d989e04cd5c158a00002e4449b7049024249b13e06bcde13806a3881393528c384a18e53744dcd808c0325a01e8d64882449696724c23c9188402e1f00b0832642049a07b2504a81997655c4b4f504c01c5712384b1a8470188da04c484ef0df36e619b21853125fcc30b880e66c4d91f7c6099ab8dd3665948c9c944c0ac501600781d1ad1b652058c4b87f1281e44884f11c4a4611411900f80604117a3f4e31273c86b5d70437d20004508927e57812c082d25281c0a280a51cfd0a12dc7102699c08c71d3e99f80c11602006004074450050b4401b01033082e81014927600c2b0b717e0f80604117a6cc8f8746b41e4488437d2000450891f8094e419a17101cfe970,
  0x16c0404c18030ac15d7b03b17411c678fa7e2714fd14607052cfe1c88225249d99f7dc095481b78166a4a095f8142200c0871780f80604118010df4800172228d7c1300e084460231261280707c4e813c6e17a0805dd030912905e49a9580764e01a88202e56ceb93535e2049711e0623501291d48e364d595d3d44381712c0662152204d1aa48cd010b33a4acf00d735a372068c80464915d97f30c4a461141190484ef1866c8614c48cb33649cf213e06c4f4e28fa7e2714fd14607052cfe1c88225249d99f7dc095481b78166a4a095f8142200c0871784ec6283e0181046010d3904dcf78437d20005c88a35e33209007042230118930940383e27409e370bd0402ee818489482f24d4ac03b2700d4410172b675c9a9af1024b88f0311a80948ea471b26acae9ea21c0b89603310a910919a0216674959e01ae6b464023248aec669a52dc0f8b58d1088034248cd1a4090678ad0640281b8b239c138e5a002980e4a8c1039a888b9a132da8409b9ef21a720689a735c124d8c0c24e790de8a327c0d81535727a7146599b08e33c1389e0aebd87d3f1364ce0e2a1e2c40f0d33952c26cc5f98c09a3546e40f0762e8bf9862523089d8c528232033909242778c336430a6241a85129e1740200200e16c8136020260c018562924eccfbee04aa40dbc0b352504afc0a110060438bc07c030208c035aeb821be90002e4451c882212cdca153763c0b803f0b0040ba9ff0b63ac000563785c8a8c1066058d9c1b381c484ef1866c8614c49a9282095481b781657e0508803021c5e03e018104600437d20005c88a3903720784b372854dd8f02e00fc2c0102ea7fc2d8eb2a00e4a6a00394138e78b206c028198ad19c090698cd090034228d12d40f8b79a5199034e6a222e684cb6a1021a720689a735c124d8c0c08e33cde8a31f4fc4153570aecbce2a2404e2781d8ba06a144a785d0080080385b204d8080983006158a493b,
  0x1363064cfc1a35aeb821be90002e450c1b2863801388c032394dd09125a5a01e88402e59c9308f24620c9907c02c4a8198812681ec9412d3d45d95715c48e1300711c06212c6a11f7c65948c8da04c1fc4a04f11c1d1ad0dd366091f70792425801e15f4126d825163670698241b544a6a50f9c609a714fd146070524b41b313c2800e0266ae7250d0a32de0ac4e97f30c4a4611411900f80604118037cdb9213bc619b218531252c9e1ab28422a0a09f82c38cde1ae0926c60c9ad75c10df480017267e0d19e194fe88602e1f6aec859a919a6886a02524c9106b9b026c0d49a9461180646c9301224b44201711e48c929e01064c83e0162540cc409340f64a0969ea2ecab8ae2470980388e0310963508fbe31b40983f89409e2386e9b3048fb8b003c2be824b1b3834c120d4a1f38c134e29fa28c0e0a49683662785001c04cd5ce4a1a1465bc1589d33d0609c9f021e724bf9862523089d8c52823201f00c0823006f9b7242778c336430a624a593c3565084541413f05821be90002e4d8c19038284b70a31706702303c01666c7603916615a0b83b17453c2e80400401c2d9026c0404c18030ac0f80604118027e0b0437d20005c9b133d0604d99a08c099ab99d1da0ac5185882a6f20600029c6c4cf05682e0dca29f92867c8c00412900e0be96a28e59cbf9862823201f00c082300a593c11505021be90002e44fc161e2168081bc818000a71b10b015a0a84633a3b4cd89b0b0040133570b63c4158a3379030d804935f04c2baf638a7e8a30382967f0e441133efb812a9036f02cafc0a352504a493b1100601d8ba10e2f0a785d0080080385b204d80809830061581f00c082300d6bae086fa4000b91150504d99a08c099ab99d1da0ac518580206f20805b1d65401c94d400728271cf1640d80503315a338120d319a120068451a25a81f16f34a332091cd4445cd0996d420344d38350a253c2e80400401c2d902,
  0x16ba304c68de04c375a41431922245e84001851da183f17e2d8100bb1760f00583972401c2f1500725360f0a32de0ec5a19e82e1620a9cf44607c440f722a2e60e8437d2000129762b86c46d0730ac53a0f8bf07c0305b02008215c5d8bb0080081e00b00ee401cb9806a2c4e604e3968000185c086fa45cc1d0007380f03a29b0782319d1da66c4d858020099ab85b1e20ac519bc83815c598380160f45c0a20382860d99f83427e0b03b1740005cc1d6b41d48c8791225901e82400e5a4dd0211183901396724c08c4984a01c384a187c4e813c6e08c0325e8200912905e49a93806a23d2308202e4d4d788125c5dd030d404a5601d8d9356574f510e05c4b01988548848cd010b33a4acf00d735a32011924576334d296e07c5ac6884401a124668d204833c568320140dc591ce09c49cf21cb4004f81b14c0724f4e28cb33611c679518203e9f81291844ec628350a253c2e80400401c2d9026c0404c18030ac0f806041180344d38e3378434e41373de5b508173426735111ae0926c60c8571660e00583d1700ec5d04d1b056ceb91e062474ec97c082604b60a20382860d89f82c5fcc31213bc619b21853126b5d70437d20005c9bc838d683c8910ea464120072c80f41088c2d26e8b392604624c2500e1c809c3e27409e370709432f4100460192ee818489482f24d4ac03b2700d447a4610405cad9d726a6bc4092e23c0c46a02523a91c6c9ab2ba7a88702e2580cc42a442466808599d09a354959e01ae6b4640231b9034922bb19a694b703e2d63442200d0923346902419e2b41900a06e2c8e704e396800a603924e790a8c1027c0d8de8a327a7146599b08e33c153571f4fc42b8ec04e26ce29fa334118a303833a5b8a49682fe618948c2276314a08c8242778c336430a6241a85129e1740200200e16c8136020260c0185607c030208c02964f0454141a269c719bc21a7209b9ef2da840b9a1339a888d7049,
  0x107c03020c272de8446d8d423a35c7dc242ba7a821be91730740002704a5d89512d36212c6642907052cb494769c28a028a12dc6702319f80c5249d8880307251008b28466c4d9b313c2e60e80004e094430443570a01c1492d052d8d0a003827c5b03801628cb783b16867a0b85882a15c7494c07253d009cc09c72c580320140d4570d004833c6584401a11c6916c07c5442f03d0aa0dc2916b346019e90c804632cd08491a0490190fc05648cf10f93884e81b13f3863da011472742180c08b2846a8241a784c6a4c90f531e2f9ae9813b6304c69200623781311f696375a41431924f46308917a49cf095d3d434cd416f42273d118b983a0001297625a6c46d11c1f433020c2706c4fce313b3823f0158f20543e4670f72721120088a03057d048872802e60e80004a3e84413c1e869e132092bd004d304808a338450183570847c02b10f0087e9181ee4545cc1d000668128fa1106a039c250160f45d8397300ec5b8ba0400d5cc8a069c2dda18cf1965181c044802525a795f41252c9e1a60902280c1ab84221e011a93242f9ae8c131a378130dd69050c6488917a1000603f8467250d0a32de67a110fd2303dc8a81f1101c9ac87122e66c4d9b313c36c6a0b983a10df480004e094bb15c36212c7dc2409069dfa1a93242f9ae8c131a37813045808018010dd36c074450050b4611b21006c061cc51033082e8101ab8422dc5f88717800c2b0db1a84746b8b983a000cd02536212c7e19f07f08d0495e7ec698241ab8426a4c90be6ba304c68de04c374db1846c861cc50ba0402dc5f8871780f8060418403dc8a8fd2302e60e8437d2000cd0252ec5706d07333d08a038880307251008b2842e60e8003340947e0863570850495e7ec698241ab2842280c0878046a4c90be6ba304c68de04c375a41431922245e8b983a000129762b83687b19e0830810495e69e698241480706aca114b2782280c0878046a4c90be,
  0x1000508a30a20742ee199ba2d00f4720272ce498709430f89d0460191225209c03511e9189a9af1a80946c9ab21c0b89b9ef21a720719bc0004a8421642f64886b10a35f0c8050331600d4571ca09c340121cf44634cd400019c0d8e61b1862c684f8b62940e01c00b2925a01d8b707a2ecc0987000508a30bb1430c1998f484c4fce30491a03ed898fc80807445006724401b003801640cc203d1762e8100b76860ec5b8a32de281a70cf196679fb1a60905181c0448026aca114b278525a788a0302245e93d18c725131b65206cc8f8746b41e4489a94145801e16312e2e60e8437d20002095e04a21a1780b07a2ec1cb981740801d8b703e2205bb43140d383935906ae64a30380e245c678cb292d3c7d4260890a8afa091fa718d304827c0d8d59422964f0e4a1a1465bc9d9c1114060cf4201e40a843c021ef0b4cd89b366278ae9ea1122f49e8c61ea63cd499217307421be900009c1297625a6c4208bf1b50b82098130e5fcb58ba0402800e0b717227c5b03801628cb783b16867a0b85882a15c7494c07253d009cc09c72c580320140d4570d004833c6584401a11c6916c07c5442f03d0aa0dc2916b3465f4ec8067a43201191c84e32cd08cd338124681240643f0159233c43e4e20fb22e4e81b0706b24fce187322a49cf08d33505bd089cf4464f4630b983a0001297625a6c4208f41b43de1683627a3189f9c30800307b40207e2f043421354120d499217cd746098d1bc098d3c2a276710228ce1f00ac7e99c1990a47dc241b6350cd89b1bb0acae9ea086fa40002704a5d89512d36212e160bf16c0801f00c176628208c930cd90a134830a6d85cc1d086fa4001762b837615c07110060e4a26117004db2902be824439401730740019a04a3f0221a7854fd8cfbf42be824d30483570a0d499217cd74228d1182634b503e1bc098b69a41ba6d865023308d90649a030e628912381740809d8c516e2fc438bc,
  0x12500cc96c3b25630c12c2f2be6c87b939114060448bd086fa4000412ec36c430481f50f41710b352434e40d404a6b8248d92606c5e788402e1f4948837965e0200df1ac5ed0404e01c571a404d1aa371ff8cb34235cd69ad75c2e60e8002845d82515e2582009102424a43a1e01810f0e8cfbee352f78459391eae589fa371ecd187db3e03b0e4248d32dc0f8b59a319008c659a12480c8919ac1a80946699f1b26c4873ff2700d46ba3626a5184092b118064489451c809c479232da8409b9ef1c66f0689a70f8058d70490fe4a8d89d22f41008a3612f236c889ca1c26e03d9250468d42600e2c8fe027c3604b0d48fb4b1bb0acae9ea24e7844293300a15c448bd25630ca18c9096350af9b2086fa4d6bae173074000412ec36c96c3b020165d805b16a01c2a83c86e2800e09f2da15c760a32d26682314a0706750c9493f66f4519c609a0a9ab9c544809c4f1b24ee725101634166a8241a728051c9d000284090110fa35067843c3a00400c280070b60c9de1026c03e9b4101114000020d01985a82401d872134e3a19392880ce046354120cfbee38a890d4bde364f68459391eae589fa371ecd187db3e34e50021be90004a8af024198488240872406680e4381722d8100380162ee1803b16e2e60e8002845181e0a186e0ecada072b2758bc0402380c4bd8dc242364001762b847827c3619633a1884401a735008471a40dc2914e8680f42a9510bc5b01f0067a45bd089b00926be1916b34642cce8c804635cd68cb342334ce0491a0490190fc05648cf10f93883ec8b8f52284e81b0706b24fce187322a3da0114727421a1797a0806a5051652325e46d9600781d1ad04c01c58c4b87912213c4712b1864f46314319212c6a15f364214999273c26b5d70000825d86d92d04b0d45c8b60400e0058bb8660ec5a0a32de1620a99e82e15c7494c0722e60e800284518d895007853a1a0b607002c4f01c1430c01e8bb,
  0x135f0c88602e25630ca18c910a4d8248d019a6707e02b1f2710d6bae0001049114621c3e8b217b1ac4ec7a10a88e0c8939a224b0f0664431f7114001422ec128af12c1004884390e049118249af3906c5e790c05c1f49490b33a5e0200c80465ed04083796334d115c6901346a926064371ff9258780944b8df31a5881e0c06ba585050bf3246a2010f722a35ddb8726b232ccd87122e6b5d70b983a000a11760945789608024421c870fb88b0e40e34609234cb703e2d668c7b91519008c3935919666c389171f510c12c422da840689a735c124d89c919a67c02857286324258d42be6c8919df2500cc96c3b25630c43440086fa4d6bae000104bb0db21f1109c8f6054229ef0f572c6a22093f46e3cc9b800284578910871980907d44335242a190d404a35c9788256a2149b17a0805948c9791b61d1ad04c01c1e44884f11c48cef9593d04a0198d93566b8249b13926b5d70002545d82512c21e0962143a33efb8118962c00f0b1a0b354120d3940000508af0871f46a01244106449dfe1253423eccd8ca046324d196a07c5b5081ae0926c4e48cd33e43a1f96f1a61221f0f72722280c08917a48cef9280664b61d92b1866b5d70000825d86d886880f3c3e929106f2cd80492f01006f98d35e720bda08180d748602e2b8d20268d517e63c8599d1b8ffc7a02a19008c6bbb71e67046599b274aec7d3fc19a6889303224b0f0a18c90963504093124677c9403325b0ec958c304b0bcaf9b21ee4e4450181122f4d6bae173074000412ec36c4310e87ef2c413cf1be6d03ebc909a354b103c2ca7286e3fe2c29cc883611aeedcd9bc122a748879c9360124d79a71a0ef01985000400803b9003e2201a8810e4d640e33e19666c389171f50f4028571024c4919df2500cc96c3b25630c12c2f2be6c8d6bae000104bb0db10c1221f1a32d4da064023038d186699f21d0f0659a12480c893bfc286324258d41024c4919df,
  0x140e5681d95d3b04801891d1ae564f404a8844a01992d89a47df18dd3665948c9600781d1ad16312e1e44884f11c6b8248248866c4e48d9356334cf90e8984ac619431926b5d700008221cbb0fa2bc48a271352f0100410172f70c84092e2166746a02519008c6b9ad1966849203224e784429330004a8bb122198360d796425b134118c933a334ce10a05c3f01590d3903e4e21ae0924e81b1b185a4fce18248823d8151a93243d4c78be6ba304c68de04c32cd08dd8564901915d3d449cf092c8964f46314319236e240f326e6b5d70000825d8438fa2bc4888744c05c42cd490d390350129ae092364981b179e2100b88379637cc68c06ba1f4498bf3181346a82200e371ff82580635cd68cb342490190f805649cd10fd3383322502111812a249593d0204989280664ac619ad75c2e60e8000825d8438fa2bc4888712c8960c8939ae24a6846c02519408c6a9a9192674854471ae4bc412b52f4100bca072b40ecae9d82400c48fbe31ba6ccb29192c00f03a35a2c625c3c89109e2387ab9604910c9d23827e8dca18c928e4e8ac9e82500cc958c323a35c25449086fa4000412ec21c7d15e244438960cc8940c8939ae24a6846c02519408c6699c1aa6a46499d1f80ac854471f27107ab962740d86b92f27e70c412b51ed008bd040352828b29192f236cb003c0e8d682600e2c625c3c89109e2381244627a318a18c928e4e8409312b27a09403325630c000412ec21c7d15e2444389604a8920c8939ae24a6846c02519408c6a9a91926748544719a6707e02b1f27107ab962740d86b92f27e70c412b51ed008bd040352828b29192f236cb003c0e8d682600e2c625c3c89109e238124461f711487c4428e4e8434402b27a0919df1024c49403325b0ecaf9b2096350958c327a318a18c9000104bb0db8910c4678cb39a8042200d29d0d0238d22a21781e85506e148b603e2d668c033d22de844640233601246599e,
  0x1032354d489128a428170e404e4dcf790d39038cde1ae0926c4e91146c2444e50e1370591e488f2466b5d700021c3581207d8b00986e8d51b66c82600e2bd00c2788e173074000de1f24942515804b15ce410c05c6b82490b3526c5e78d404a1f4948d92605e02008402e5ed04083796571a404d1aa205e70dc04c4b6290db89050c648cb34235cd69ad75c2e60e800082488870de24a5da2b44e1f645c430180e0d64459390e6454448bd000104bb1222bc3de2a83224eff0929a11f666c6502319268cb545325630c6699f0001049110f1ed1521c81c68c1246996e07c0142b92b186334cf8d134e5b5081ae0926c4e48437d26b5d7000082488878f62d514e1c81c68c1246996e07c5acd18c8046334cf90e7fe2049588c032244a288f2463901387c02c5b5080e3378344d387f2546b82497a0806c4e91791b6451b084c01c444e50e13701ec4904b118591fc02000e0961782346a57d049a60906aca10f72722280c0878a26a4c90be6ba304c684f86c378130d735a32cd091f69637615924064574f51273c20142b88917a4ac6194319236e240437d26b5d70b983a000209762444b62943119e32ce6a01088034a743408e348a885e07a1541b8522d80f8033d22de844d804935e7208602e21f140b59a32166746402319a670248d00422547e02b2bd1387c9c41f645c9d0360e0d649f9c30e64547b40228e4e8958c327a318a18c91966849203224e7847a98f3526485f35d1826346f0261bb0acae9ea1b7120d6bae000104bb12225a21e2880704624c128910f89d0bd0400f0d68489482f24d43a9192700d4410172c91349b9ef26a6bc4092e35c1246a0253627246c9ab10a4cc6b9ad2480c8939e135aeb80012a2ec4889682019843e2835d1826345f9921bc098d44021bb0ac7b9c32ba7a89f0362580cc9d9e225277c958c327a3186dc480001044397624713cd490a864350128d725e2095a88526c5e820179,
  0x12584a88717804a3e8a30cc8c87208602e35c1248599d3631846402335aeb80014221c3e8a30cc2763d06546304a364d70d53524981910a05c494d090d33c0009110e1ac32e310cb19d0c42200d39a804238d229d0d0b603e2a21781e85506e148b59a300cf48640230923407e02b1f2710b7a110005087d1461984ec7a1b1195184658ce862110069cd40211c6914e8685b01f1510bc0f42a8370a45acd18067a4320118cb33c4301710b352350128d73604d81a96f4224e4f81b00926bcde0e204e4d4a30e12862300c8d9260244968491a03f0158f93886b5d70002844387d1461984ec7a08e1c8216300271ca6e8709432d00f4460192ce498479232ca4643e0160e8d683f8940f22441245e0462342600e09f174b1a0b354120d499234e5007d91717cd74430180e0d64719bc182640459390e6454d70491ed150d89c919a67c919df1122f42000c07e308d6bae086fa40004a0f44a44810f8be830d92772bd10c919df2863242000c07e30821be90004a4660871f4588110248bc830d93da2bd10c908d904a238a18c919a67c430181164e4448bd1ea4507d9170e0d64399151ed150919df0800301f8c2086fa40012921e13e2ea0c364f68af4431f645c7a91410c060383591164e4399151ed1506699f21c0b8859a921a7206a02535c1246c9302423641288e362f3c4201709c038419350fa4a4268db1966846b9ad24677c448bd2863242000c07e308d6bae086fa400125094200949798b86305f35d1b8098609901b71207b4540800308702e07e308919ac2166a4940331a8094969331b24c0420171064d4bc0401ae6b4959e0086fa4001251bc5e8860802ed16c0b88326a214999780804b01997740c4a4f40002545e8401598b46285d02030cd905ba5f30a774bf9da2827d08f4362b00ec2700e2b681c268db2ba7a8bc0402580ccbb9342524c45cc1d086fa40012a2f412840c5906a4e4d893528c3601288c,
  0x119918c7e02b1f27107d9172740d83835927e70c399151ec0a8659a127a78c0010e24a508791461e91c6010868cc6a4c90dd3182f9ae8c131a37a378f72720008702524a4882088b8e0d24e3a1f2be6c8d44021b4098434661ba3542600e096368bb45609e2387b9393565080010e04a4949104111637a3798d1bd1586035d2ee3685f98c0940386e46609e2381246d2480c893bfc3565087b939114060448bd080030919df1024c41f8c209b1a094033086fa4000fa21c4a84312c8dc120d3a09352648af03c17cd74b19b4182634b08961bd158110072ee4a0108920f40583f92412006446c6c11e4b04146a0fb160659a11ae6b40010e100488209aa24a092368251b26c46a9a92700d48502e26e7bc869c835c124d8c6b26a518d6bae0004386b07c11b1b0e51106c2591e81153a4394de8000f8234d8c6b05c42cd490d390350129ae092364981b179e2100b9ad75c000870802443286b07c1051a8d196a6d03201181c7fa32cd092406449dfe0001f44a8910f61991a40c08b27221e218f67f8334d10fb336498190ca76e494d68d67fe57c4a82000e096338dd1aa08c4688126248cef88917a50c648400180fc6112806610df48002584a88704d8d00986d9b21be634af03c180d74b0a0a17e648d44021ee454393590e245c7d46510d198b18970800301f8c22500cc6e8d5086fa40012c254438268258ced746098d17e6486f026350120d3a091b66c8d59422bd0bc450181122f4000411b8094434666ba2fcc90c131a6a2010de04c3dce18db3644f81b15e8064ece21240643e0159273443f4ce0cc8c851c9d1233be564f413d18c1000603f1844a0198dd1aa5e46d8b983a10df48002584a88704d04a3e843c653745a01e8e48c059c9308f2461f00b07b2505d82017b56a2100b88325e35a310ca8c63d5cb13f46e4e91c08126248cef9593d050c648400180fc611280661fc4a1652321d1ad07912210df4800,
  0x12f236c2600e2763146e9b6308d90c398a1f6c4c678cb19a6707e40403a2280300200a168803602066105d02016e2fc018560962303d892086fa45cc1d0000901f95e08a0842747b0765650315b3d25d82012a0665ec9b12d2664a46115d62c47cee9846c861cc5141190604c38ba0402dc5f8b983a0001f97810b1e8138e528a38cde0900326b82488f2466c4e907c02c451b087f254444e50e13705e8201647f05dc9a08d2566b5d7000048370af07a09c5e040c7979c201e792d3c220c9912606435ddb92a470494f19233404f01b0c804632cd213f38c334ce16c07c3ed898fc8085ac688cf196111f996f42243ce49b00926bd0997207e5c4fe94c07253c7517542e160081bc4d815c598380160ec5b8a080a28cb785b1dc6798a89f8ee5249d8880307251008b2846a8241a93242f9ae8c131a1f4498de04c088039b341869d048db3640844a93b18a0f45d81d114374db1846c861cc50370a45442f0060040142d1006c040cc20ba0402dc5f8030ac10df48b983a6b5d700010c0901f95f8f07cca23502940e0be96a28e59c5cc1d0000fca409f8eec54cfc0613e5b444018335084e4a20116508d504834e824af4751fa7185cc1d0002189f8dc0886a012c768102200c08b8022e60e80010c4fc220252bd1d40c08980c7251308b802679fb1b65200923995f364368131ab32637cc6887178374db1846c861cc5045808018010050b400c2b01d114401b01033082e8100b717e3f4e313e06c4ec6293d3c62e60e80021c4941f8c18e84943d0162c8fe03f92a09f0d8bd4592ee4d0403ff0fb1606b9ad2ba7a896033252308959e01ba6d88f9dd308d90c398a1740805b8bf096350af9b21730740010e24a0fc6d8248e60986e8d51b66c82600e2bc0f0258da2c2828bb4563510086f98d1ee4546035d0e4d645f98f0e24507a47128e4e87993710c06045c70286324448bd09e238b1897000438129252441063919c,
  0x190c6b06a0252451506c9ab21d2103dbc82f24d46b92f11e4b0a18c91be6346035d17e630be98516c0805d98a30cd90c29b6173074000240823d86e88390a0644892411b1b03f0160fb1600002411c3583d10e9091603e46a1aeedc6599b1f51b887c5424677c9403325a4cc4201725630c7b939114060448bd0800301fc7f086fa400086048200414838be43a341280664b49989125a2100b88325e35a400818f25e46d84c01c1ec4904b1180800382346a13e4092b1863dc9c88a0302245e8400180fe3f8437d2000430242bc3724119b1f51b8653b721f174919df2500cc9693310805c4192f1ad20040c590963506d0262f63706f8d625630c7b939114060448bd0800301fc7f086fa4000860485786e04f9026b06a0252451506c9ab21cffc000240823d8af0dc10035a4003e2d668cb78d319008c2433e19666c7d23a2166a46a0252da8406c9ab19a67cd704921cffcd8bfe1ae4bc4101710b1e8bca072b40ecaca061024d0bb43609d1f8afc782bac588f9dd1ba6d80e88a308d908036030e628c09872066105d0202823209d8c516e2fc21be935aeb85cc1d0002181203f8fe0f8b59a32de34c64023090cf86599b1f48e8859a91a8094b6a101b26ac6699f35c124873ff362ff86b92f10405c42c7a1031e4bc8db0980383d892096230100070468d49d8c503a228803602066106e9b6308d90c398a1740805b8bf086fa4d6bae1730740002407e5782747e00e0863d82346a13e1b1778f8374db15d62c47cee9846c861cc5141190604c38ba0402dc5f8b983a0001203f2bc1163e9ab1b0094873ff1ae4bc410171aa6b042c7a2448e0bca072567a4ad03b2b2818409342763146e9b62bac588f9dd308d90c398a282320c09871f6c4c678cb19a6707e40403a2280300200a168803602066105d02016e2fc01856086fa45cc1d0000901f95e08a5de3e0251b26ac6a9a921cffc8523a1ae4bc4101710b1e840c79,
  0x10160ec5b8a003828cb785b1dc67a4589f8ee7251314969e6d9481b323e1d1ad0791220924393b18a0f45d81d1140dc291510bc018010050b4401b01033082e8100b717e00c2b03e018106440437d22e60e9ad75c0004315e91a724873b71ac8e8919a0216674d804919008cd7a10196690b648a33d22c7d9c519a6709e0361f901c9fc0811006045c8933626c1335710b1e84fc77392898158a02f236ca4b4f36ca402600e2be6c8258d409e238d991f0e8d683c89104921c9d8c507c03020c88086fa4d6bae173074000861b7230fd1460707102694b55471d3e800364520e409e33d22cfe94c0725c01f94f1d45cd0997542e160081ae0926f1558571666c5088380165b81f03b16e5ac688a0038112030a32de16c771411900f45d9510bc018010050b4401b01033082e8100b717e00c2b1c944c6d94809f8ee525a795f3640924383e0181064408803022e449ad75c2e60e8437d2000430db2d867e453b71ac8e8919a021667464023196690b603e2de844879c9360124d7a132e40fcb89fd2980e4a78ea2ea85c2c0103789b02b8b307002c1d8b719a6707db130b63b85034e1f9010b58d119e32ccf3f628c0e022401356508a593c36647c3a35a0f22449d8c507a2ec0e88a2a21780300200a168803602066105d02016e2fc01856292d3ce4a2636ca40af9b210b1e8bc8db098038258d409e2381248707c03020c88086fa4d6bae173074000861b622e44c6a1aeedc6599b1f51b887c540fa4a4919df1024c4bc040106f2c940332f6820969ea2b8d206f98d2ee3686035d0940387b93917e630268d51140606e466286324958c31122f42788e04921c5cc1d00021820c886ba2fcc90c131a6a0240de04c69d048db36457a410dd90c6aca108a0302245e8400180fe3f8437d20004302490e7a8ae3482580ccbb9342524c440483107214958c32863247b939114060448bd0800301fc7f17307421be9000218120dd,
  0x135aeb8a3c912872649ec981e7240000252443587a15c19527c138e5374384a196807a2300c96724c23c918002c83884807d93d0c84293625725c00164244358851af2f72748a8f60541c9ac8f531e1c48b8be6ba3ea320c131a5e5038de04c5681d8dd36c564f41846c84a0199873bc574ec12d3c2334d1120934498190d776e4963910f3926c0249af42032cd212393613c470f392051e4892b92e1024a1ad75c000128da2db270c68c06ba378130bf3243746a9a8804130070f738612c6d13e06c5da2793b3c421a4713d9301024a00009c36891c9b79e1f4948837965e0200df36e5ed041866c8571a59853ba478189771b44746b84a01c205e704d8d04b4f09260644963904f11c32cd210f3926c0249af4202e60e9439324ae4b8409286b5d700004a5b4900d624526864840928000a1c9918c1024a00027b2606184092800095c9717a1024a0001132582b84092800002c9501810df483f91e0002049428021a4700034f24c9e88691c000c4c9227421a4700028f2449b88691c00079c9017821a4700007f23c9487c79e5e23d08179c2111d12d3c220c990d776e4981912a47048cd010b33a320118cb3485b01f16f42243ce49b00926bd0997207e5c4fe94c07253c7517542e160081253c66f1558571664f01b0380164fce30cd3383ed8983b16e3f20216b1a233c658a0038112030a32de16c7719e62a27e3b9492762200c1c944022ca11aa09069d0495e91a6a4c90be6ba304c68de04c36e461510bc018010dd36c074450050b4611b21006c061cc51033080f45d8ba0405046413b18a2dc5f8030ac0f806041910092438437d26b5d70b983a0004348e2521f1e79788f4205e70844744b4f088326435ddb9260644a91c12334042cce9253c63201193c06c32cd213f38c334ce16c07c3ed898fc8085ac688cf196111f996f42243ce49b00926bd0997207e5c4fe94c07253c7517542e160081bc4d815c59838,
  0x19324f64c0f39201024a08691c0965380021c35841ca83c24981912c8d04963910f94c48cf113a06c4fce18f68046a5051600781300715f36412c6a0da94a58c4b84f11c4ae4b8409284f64c08691c00012ca704a354d78d725e4d01a88202e4e4a408525a2424f1373de38cde1ae0926c4e48d93565948c8746b41e4488812681f00b07b2505da240da94a1fc4a1ad75c1024a00004a43e5303b2ba760ada072400c4bc04023acc4bb9280f40583ec9e1c66f0d7049362724874a423ef8c6e98c17cd74609901ed28c4892d2f6ad4420172b27a0409312500cc969e124c0c8929ad1064bc6b4a224726c2788e0fe250b29190e8d683c89135aeb895c970000946d4a53b04801895c0764746b95b40e128071788c8136340cd344564f41280664b4f0926064494d68fb22e1c1ac87322a47df18dd3182f9ae8c13203da518d694448e4d84f11c51e4892b92e000128da21d290cd8ca76e3e9fe10f8a84981912535a4ae4b840928000910d71ed28c9487c8d45e0200cb8c45ed0408179c43e2a0837965721592d8a43dcc81771b4301ae84a01c2fcc604d1aa370130df94248e4d84f11c1024a00004a3686b4a206a4e4a41373de4d4d78908be6b8248d404a1ec941b1392364d597608043a341791b61300704b1ae4a01991c0625ed0412d3d4484ec15c94047cee8f531e611b20be6ba61cdb8c131a13c471ad75c4ae4b80004a4886b0df9424a03d0162ec1003ec9e2f281c489482b40ec9c0352b27a0bdc9d26e7bc719bc26a6bc859a92500ccd70491a8094969e13627246c9ab24c0c88746224a6846549f0fe250b29190e8d683c89125725cd6bae000094910d61e8572501282ec1003d0162f281c3ec9e2b40ecacc5a2f7274489482700d49a9af1024b89b9ef1c66f06a02535c1248599d1b26acd8c6119008c874630fe250b29190e8d683c89119a6707e02b1f645c383590e64547c9c42740d89f9c31ec0a895c97,
  0x11a03f267800093355101aa99c000e4cd44166aa670002c734d0615e99a000d9cd236457a668001b73444a95e99a00010cd00563ee648f99980007e4cf09069e499a9996000d54ce88650e4c9239743365608691c096538fb992000af4cd3884ea628001f3330c90be988000d4ccb3182fa620001bb3288b8709860007dcc92281c2618001eb3207e07098600032cc710e1c26180003b3181b13d9304fe60800275315ae8c19800005f4c46b21ce5f0000e130ca413897a00048cc23863da5e00027f304c80f697800060cc02723da5e0001172fc8a8f697800039cbe06a4de599359760009c4bd8a81024a10e95648e5d0001ed2f0d78d49700009acbb3583525c0002472e8d48d497000085cb904a366568d796e0006a4b80805e5039771b45681d84a01c574ec04d11a481ed02200e6cd0602112a57a218fb22e3d48a0706b21cc8a8f694613e2e9233be5662d1280665ec9b12d2662100b88325e0965388691c3365614393243a558819544ae4b8001af2dd111ae95e000e6cb64266ba578002e72d5081ae95e000b6cb43de6ba5780026f2cce41ae95e00086cb23786ba578001c72c4d39ae95e00068cb00926b5d71b195c000d74af39243a558003632b8d590e9560006ccad33e43a5580019b2b02017940e5dc6d15a0761280715d3b013c6b1207b4378131b341836cd90dd31857a218f572c2f9ae8cd3443eccd93f386304c8126064329db8f694648cef9598b4136341280665ec9b12d2662100b92535a20c978d69520965388691c50e4c8819544ae4b80021d2ae2912389e4b0199772684a49884092821a4712b92e00040caa05c434e410b3526b8248d404a6c4f80d92604e1e688402e2363607d8b020e541ad75c0965380021c358404a98c63ec8b8cd3444e81b0706b24981913f3861cc8a9258e23d8150f531e2f9ae8c131a379e58cb8c41344692d8a448e2782200e5dc940211241ea4208f25851e48943,
  0xa072f13a0ad4e90013b09a9789d000041ceb0664ae4b92d9ce000944ea0765766f1599cc000ad4e90805ee709779ca000bc4e88a448e5d0409285de7280025b39e2d12b92e2065517b9c2000acce61b412a700002ef3946b84a9c00008ece46c861e6e80030938df18dd99413e6e00023f3893a0919844ae4b9239744d65d87d9b6000bdce101c13e6e04d9b4000254e03b64826c80030337cec1209b2000aecde36e37a6b80030f3746b0de9ae00027cdc12608a6b0000fb36c468229ac00026cda7b43d66408691c096539b39a4000904d94e6096539b39a4000b0cd804c376650db9a20006f4d700e096538219a0000114d6
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 25 67) ((List.range 551).map (fun i => i + 1)) 11 cert = true := by
  decide +kernel

theorem edge_ok : (25, 67) ∈ E0 ∨ (67, 25) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_27927

open PEqualNP.Outside.L_lib_27927

theorem PEqualNP.Outside.L_lib_27927 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 8), (0, 9), (0, 10), (0, 42), (0, 55), (0, 65), (1, 2), (1, 38), (1, 43), (1, 66), (2, 3), (2, 17), (2, 28), (3, 27), (3, 46), (3, 66), (4, 8), (4, 11), (4, 18), (4, 42), (5, 12), (5, 19), (5, 20), (5, 58), (6, 67), (6, 68), (6, 72), (6, 73), (7, 25), (7, 74), (7, 77), (8, 34), (8, 76), (9, 14), (9, 26), (9, 30), (10, 22), (10, 30), (10, 49), (10, 52), (10, 53), (11, 34), (11, 41), (11, 60), (12, 36), (12, 47), (12, 62), (13, 15), (13, 27), (13, 39), (13, 77), (14, 55), (14, 68), (14, 73), (15, 38), (15, 43), (15, 50), (16, 18), (16, 29), (16, 31), (16, 32), (16, 42), (17, 27), (17, 74), (17, 77), (18, 40), (18, 41), (19, 59), (19, 67), (19, 72), (20, 23), (20, 59), (20, 62), (21, 23), (21, 35), (21, 49), (21, 62), (22, 40), (22, 54), (22, 65), (22, 70), (23, 37), (23, 51), (24, 67), (24, 71), (24, 73), (25, 38), (25, 46), (25, 50), (25, 64), (25, 66), (25, 67), (25, 69), (26, 54), (26, 63), (26, 68), (27, 32), (28, 29), (28, 43), (28, 74), (29, 39), (29, 69), (30, 42), (30, 63), (30, 64), (31, 36), (31, 40), (31, 70), (32, 39), (32, 46), (33, 41), (33, 44), (33, 48), (33, 60), (34, 71), (35, 44), (35, 48), (35, 51), (36, 58), (36, 64), (37, 59), (37, 71), (39, 43), (40, 52), (41, 52), (44, 71), (45, 59), (45, 67), (45, 71), (46, 65), (47, 57), (47, 63), (47, 64), (48, 49), (48, 52), (49, 56), (49, 57), (50, 77), (51, 71), (53, 54), (53, 57), (53, 63), (54, 75), (55, 61), (55, 76), (56, 59), (57, 62), (58, 70), (58, 72), (60, 71), (61, 71), (61, 73), (68, 75), (69, 74), (70, 75), (71, 76), (72, 75)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 25 67 edge_ok _ 11 cert cert_ok

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27896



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

end PEqualNP.Outside.L_lib_27896

namespace PEqualNP.Outside.L_lib_27896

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

end PEqualNP.Outside.L_lib_27896

namespace PEqualNP.Outside.L_lib_27896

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
  [(0, 9), (0, 15), (0, 59), (0, 64), (1, 51), (1, 59), (1, 62), (1, 64), (2, 12), (2, 35),
   (2, 67), (3, 10), (3, 51), (3, 59), (3, 60), (4, 26), (4, 29), (4, 36), (5, 34), (5, 39),
   (5, 40), (5, 66), (6, 39), (6, 40), (6, 51), (6, 62), (7, 22), (7, 38), (7, 48), (7, 52),
   (8, 10), (8, 26), (8, 36), (9, 44), (9, 65), (9, 68), (10, 33), (10, 58), (11, 50), (11, 54),
   (11, 57), (11, 71), (12, 37), (12, 55), (12, 71), (13, 25), (13, 46), (13, 48), (13, 63), (14, 20),
   (14, 42), (14, 56), (14, 72), (15, 36), (15, 68), (16, 24), (16, 36), (16, 49), (17, 28), (17, 31),
   (17, 53), (17, 70), (18, 35), (18, 50), (18, 57), (19, 48), (19, 52), (19, 60), (19, 63), (20, 37),
   (20, 50), (20, 71), (21, 27), (21, 32), (21, 35), (22, 43), (22, 63), (22, 69), (23, 27), (23, 31),
   (23, 32), (23, 53), (24, 43), (24, 44), (24, 65), (25, 38), (25, 60), (25, 69), (26, 30), (26, 58),
   (27, 56), (27, 72), (28, 35), (28, 41), (29, 30), (29, 35), (29, 45), (29, 57), (30, 34), (30, 39),
   (31, 41), (31, 72), (32, 54), (32, 61), (33, 36), (33, 60), (34, 45), (34, 49), (35, 42), (35, 55),
   (35, 56), (35, 61), (36, 40), (36, 43), (36, 62), (36, 64), (36, 66), (36, 70), (37, 41), (37, 72),
   (38, 47), (38, 63), (39, 58), (41, 55), (42, 50), (44, 59), (44, 60), (45, 65), (45, 68), (46, 47),
   (46, 52), (46, 60), (47, 48), (47, 69), (49, 65), (49, 66), (51, 58), (52, 69), (53, 54), (53, 57),
   (54, 67), (61, 67), (67, 71), (68, 70)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72]

def cert : List ℕ := [
  0x16958014a1405477838754452375d3a0d91c0c53d7491f73d217713f7a0794596e0f96b8496d83400695801491984c090bca00c49e490323a82848dd739db34703147e1149d101e0151dd185f8415f6100b60f3a54b14cd32681b45dd42654d1d51422d3427552485dc001a56016b8480f144d8154d74883246830495d8465cf001161492647e11024312782f268ea0a088060e76d8874bc00228e80b17d8400f154d7144db468305f041465d25fd304f036220184eca221c9922d344fde845dd414cd32681b2654d27552001a56016b0b60f03c5136c553697c105260c97f4612543c006005248877838151d5171e5105f041498325fcdc494d91480f154d74683048dd745dce4703147e0c0bca34f0364ee0b39d4a144d22601b465d526d4e1dd1522d3427552485dc4fde8001a56016d835171d0155f0411e5105fd30498322201848c9f21c990b0090c49e3a828495d83a5b40008a600763982e47e0c27830024ea0a02f268e96d0880611e0c4874bd1d75d7c105220c97f371253645203c5535d274411a0c07805517744754442d2888b4d121770774551975451348e75289806c9b5389d54800695805b53b82dd55b03e460305bd1646cd71e0151500f1dd1814cdc5f841606091d51145dce5ad4d144d25f52f4e836470312601b218184f5e747ddb26d512253322d3427552485dc4fde8001a568e0a7596e0f91a0c16d45519358760545203c7946455374001416a45874606096acdc004006a6086a0dc0040064607694dc0040061606688dc004005e60567cdc0040041e04670dc004003d603610dc0040032e023d0dc00400196013acdc0040017e002b0dc004000d5ff1fcdc00400075fe1f81a0000036dfd1ec1a000002c5fc1e01a0000027dfb,
  0x16361f344822e820088072dd74084840948c4b5e20019d5b5932e1883b623014191d0151bd680f5340d56716d371600a00c098840d88139795620f15f6e4272356155cec0a4a0070f15d8a3554ba080b75c4b959965708ce090b207d0a0b8d362cb55b50f2c007135140bc3c02d11720392c58810d8d87d8b778ef214d12092a0cc2201d29780212283b2d513730171d90d718252312d7889f7ecb17f0006756d64d8f888080ac980a4945e8404d8355dc5d4d4575e605000264e0098840200c5401452608425983d61c625a45c61606000065900d880293b5b93c48f5783c0aa1c585e44d8354d61e4e61d0261a58e192ed735a5c4348244382e33d8942cae00c4b4402f0e00b455ca0f4b30ecb544dcc05c76435c6344823bc850019d5b4236361f860431b9600f0180155f78c151bc00059624d61e0f5651c96716c140140a00c191c40d164000596802139874405dc965ec5f09808030030a49402c585e605000080a9378700506471054724e0355903d4dc5859c5202803010020346201c560261a00016009684d18786c0201c5601452618425983d60c605945a61606000025a009868202dd742e5543b0292801c3c5bb28d5827dfb000ee2e9638640a0dcaa0cca52881c0f80c28557104bb0d5ff27dfb0004258618088c35f4c54f1460e08e0654b7ac9150000231483194585dec5603b5003757570515402d01f240192cd6923d3c35825310223559830d8031d823659a2c5fc0008c569425d571859121d8154f0361d5174edd15f041458305fcdc464d614a1446dd61e5165b83e5ae125b60d4fde8001a56021543874055220c87744925761273693c0d91e0c45403d3b7451d73851355160c11984d217713f7a0794591b7596e0f96b8496d83400,
  0x13be310a4f15d8ef214ba0802201cb75c421204ce8b98810d8b894935110a0b98d2cd0f2c03c02c398bced8b4088ad2d788252303b2d5137310d718002e19d5b5938c1c44382e5a21a42cae00c4b0010c024398bc243458d34d8b4a8334502f4a5dd445c8001124b0ce6262e55ca0071600f0a355563794ba081388855f6e4b75d0272349f7ec002e0093b62d094d5660d74a9700fc8205d75608854a0c685d440dd417b1580ed5d5c0d95a88148c8d4d4002954856972508b58b1c24282e5922043cb001c4d0f00b0e4b1622232e5542801c28d585883c585e44d8354d62a57db93b0293c6293be2809c965d8405ec5f0300302e274e6260ecb505c76435c60948c27dfb5e6050019d5b5930222b2c43802d8888c3d134b955006008a007005148a356166891628783b2d4031518210987188ec0a4f18a4171d8ef8a027259761017b17c0c00c0b89d39898252309f7ed7981585818006756d64c084d62a0d53587937871636ec2b23c00058084e0f18a42a3dc923cc870a808080070a48e08c853d60300024098ef8a2244d03559c5b4dc580019d5b5934e00b89c3c5855757db92801c3b0293c57628d553bc852e820088072dd71084812e566338242c81f3458d34d8b2d56d4a8334502f4a5dd445c86204362e25634b30f00b24d440e4ae4282e43dc45a21d58de50ecb544dcc05c76435c60948c4b5e227dfb2c5fc0019d5b593021398981218cf619cf24a0332581a4adde25548196010012c2498b8942a3dc923cc870a808080070a48e08c853b8293b623624b10e00b0f4b04382e42dc22e5545903d2801c5a4743c5bb28d580600558a1e09c930546f0ecb505c76435c60948c3d60327dfb0019d5b59359935890334a58c4adde338246284334d73,
  0x11e51960215001a50b96b8fc4362dde635ca4a8334502f4a58c4458933a3d4e63a5861810cb933023325865a83e0261a4b6355bdc75a5c425d4644dcc5b63700c4b624b132e02000b86743943e3e0cd297812b6358e110d009193230d320c248f19181c002e12c021604e0ce8f42434d73344822e820088072dd74084843b23b000b8021604e0ce0923c5d8f00a4ba8e4ef8a0278e000021604e0243b23b0303f2e8411b55e0f0168756379561860005a008109398e8354d5e34de1c5783c0ac8f58e193c0293be2809e3800008580242e8ec4e2398702b249360d4f60a93524cf3240f580c000213809e380bd15729116258c10cce0918b778d16352a0cd2d8d5892c43802c975183d2c10e0b90b8d139795620f16155ca0070d35cca3554ba0815f6e4b75d0ec0a4ef8d8f18cc098c929780212298e111938c10d718171d83b2d5137309f7ed9181c002e19d5b6370bd15729116258c10cce0918b778d16352a0cd2d8d5892c43802c975183d2c10e0b90b8d0d320d392542401c2a8c4232143b2d5137300067416430204a0083be3606895520933c18a10c620498d77c673e06580400259884b635014191d0151bd680f5340d56716d371600a00c0d880071343c02d65708392b8000e8160213842e3410d898b98b894935112d6390a0b8d20910f710cf5c58d87cd120968874b60802201d388a4bb5d82521913730171d90d718212298e111938c0098c99181c002e19d5b4f18cc436262e62e254b58e3482433d71344822d820088072ed76094863c0293be3124d444282e634b343cb00ac980f00b5e8400e62f3b62d5dc5d0ecb544dcc435c60848a6384464e305e60564607000b86756d026320a8f3240f7224260202401c2923823214f580c000802a,
  0x11400f3adb8154dd6024b3a54b14cd32681b4ede6265506804768d335fd302201821e4a0be49001a45a8782711a22a4c8392327c760542c8407545d7c104001e08a5f8523a18092c415fd18606091d815144d245dd11d5112601b4e8364f5e726d514fca4688470c009685325f52f0b499001a45a8782702e21e4a3685403d260c8533712375d7e1051c0c5816e1216d4ea0a0e7528513489806d1f76c9b545a211da14c97d4bc8606125280e927489268006909c2282f924050647405c705a03d4d8355945a4d45702242625472481a59dc3255454302e43cb00f00b42dc50e6474e64625d434202d4152c586182181810cb92249a330230ba3f32586054755a83e5bdd646a4522d340ecb55b63741e0432e02000b8675a59200505c70064744d8355a21a4d45702242624b100c4b054755861810cb933023325864e6465a83e5bdd646a455b63732e02000b8675a50e6470303f2e8411b55e0f01601563794191c4151d561860432e4cc08cc9618cb808005ad39919b4478313a028475ce39d4a458302601b464d626cd31480f1464427552485dc154dd3adb860215001a546a456cd1c0c4e60a11f73ce952d180c09a06d17354993489d54921770eb6e180854006951a1464401c21228232098e110d009193788d36399181c00338244b64378d340d55e0f1371c1632f01601442900191dd6e0f96b8fc2f26888060874b1040b50950c968d52c905137316d8dc8b4d107810002e19d6958802138051609084362dde635ca4a8334502f4a58c4458933a3d000b844988021385812c9040c0fcb71046d3202305805335880647732e02000141096f900a1498320c00948cd80b4a21400f4e83614cd34f5124950f2681b1d8152654d1d514275524fde8154dd,
  0x10c91f73d2327d180c02c0251b74c312913e0d93d4492543c76054799693b7991d769a011da34cd7f4c02f268880608b965177507545000690865ae5b741200c51a0c11f830e76d919748774497c1053c0d9814653f44c004588a0b97e4713a1e65a0c1197491b7413c0d9200c53b7991d769a011d1f845a35445334c9a06c9d9613f44d274407805477959814c43126c754509953517750006916b22e59270e60a02c024e96dc2f2817e105240c97d36d233605003c5395ceb53055350000c1804989d9609d3a0280b80939db60b49f5f041488325fcdc494d900030601263a85395c364eca24fdd30b009468300bc9d464d63a0281480f3ad4c154d42701b26e5539db6144db5f0415fd184f5122654d45dd40c49b605310016b22c779583147e11485b549cda475d73a8281500f48a0e3a54b14cd3144db39db65f0415fd18001166007726e55070a155ca3555600f0ba0815f6e4b75d0ec0a4ef8c5637942b2549f7ec002e0203c139952313b8290848a3c486638440924364de24b25224d414102d4252e22a4f5ae464e25133e4d0ac985e8403b62d5dc5d0ecb544dcc5b637696486460741e045e605000b86740994e4e6262e0ecb544dcc0019d024ce2492c94a4e6262e24e504b643094893d82a05c703cc904d83509a214d4573d6030003a4496c6900933938944b04382e0f00b435c30e44b5983d00a1a5a47406005054755aa4f22d2e4202d42d44415415945a41e040003a5b1a40241624e509311b7589d53c794596e0f8005b1a42296a93d454322f2501a0e00b25d490f4b36304362e250003a0252c62092939763c0292e8203be312dd71084813b62d0ac985e8405dc5d5e605000b8024cf934364fca44f5d20c009460300b49c45cd539828,
  0x114402008051303a99c0988427240f20a9619793995021228f7224f12198e1102490d93788cf9a0f580d9181c002e0065bd2d9a4bc5883c10a4057de30546f4d0354dc58028030362059451008020144c0ea675865e4e6543c5762e8200264d2dd7108481000b80196f33e6878d340d55e0f1371c1632f01697442970005bc084e1600ea6778d340d55e0f1371c1632f016974429716e0f96b9956197939950f15d8ba0810f2c0b75c4212043c02cce8b89351c392c5889912d9880994da59216d8dd137303b2d4002e19d999432581a4202d255454152c4302e21a5b42dc541e04001a42490e5ae65860432e560904cc08d39918c96196a0f96f98c3b2d5137316d8dda59200994d2d988cb808002e19d622640b90d5150b2b8940683802c975243d2cd8c10d8b89493505040b5094b88a93d6b618c808d0f71ccd62107810cb808000e96c6912c6216f98d712d82033a432ed76094863c261000b86752d988bc5883c10a5c57e5f5865e4e654026530848a6384464de25b83e5ae60696480ecb55b63764607000b86752d3c2612c10e0b83c02d0d514392c494069888d49750d080b5054b08696d0b714933c062048673e10781065804000e9a44b56b9802d425434152c2581a21a5b255455a83e432365be5d05c704d8353b8294d5e33b5b90ecb524cf04a4f61881219cf80848a6384464de241e0464607196010019d5b1a40212d3c13857e5f080b75d0bb554ec0a4a2070ef6e8a155c9f7ec002e0f05865e171680f40c00d6770c0b1610c0b9651c9360d50b8d01401535878191dd0f71d632f042970000e8084e16f05a5d0f56770d691710c0b80c00d0b8d00b160171b5360d440031651c9351bc3f1b0149010f71c000e8084e16f10a5c765200c526,
  0x142e75435c605c765b2725ae71635ca01c504502f18011445cb174ed0e4b46684644d6c676662e5662c81f2d62c50d001a81367dfa1b504646075e60517e002c5fc000a51a148569726ae76014191d0151bd680f5340d56716d371600a00c0988427240f20a93995021228f7224f12198e1102490d937892c9d0cf9cc0d8816570893510f580d9181c002e1120198c0590b9d4436262e62e2500112630923392c9d005064740546f5a03d4d0354e65459c5b4dc583c576028032e8200264d2dd7108481000b805964030cf9cc3e5be6a000b8448066316a5b2724b086061040b4892690950c2e8fc8b4d096069a49949351d889052d9c0955150c0b90f9bc09934ce9b961860432e4cc08d399190b714c9618392d007140600445d3b58d729140bd1172d07810cb8085f800002e11266d6b9c4f01881224a6d19cf8196010016b4352d9c05b028035983d0362059451008020144c0e80b5a5c40f4b00e4b401c5018011174ed17e000019b0210f9bc5b028035983d0362059451008020144c0e80b5a5c40f4b04382e4366d0262109c903c82a3dc89092434b22e24d476226c42dc54e6463d603000b8448380198c5acce9b92c218184102d2249a425430ba3f22d342581a69260255450ecaf41e040016b2492d4366d4b086061040b4892690950c2e8fc8b4d0968d5a49812c8f4099ad6770d0c0b90f2c03c02c3b2c98a10d0b7153991961860432e4cc08cc961907810cb808002e0386316b339889b0050647405c705a03d4d8355945a4d457054754e6460016b598099ac436262e62e254b66933e6824d414102d4252e22a4f5ad86696453202346dd63358841e0432e02000b8448066316c5be6a2f1620f0429015f78c151bd340d5371600a00c0d88165,
  0x13258632e0200024020ec5ae86711688750e0b9388a50d718171d800020f14296da15c65b27d4322f624b142cae5ae6b0e00b59c520ec4c0100201c535a21a0012c0083c02684a092d638d2090cf5c4b6080bb59cb407cd1628b35b1120bd119fc031385c04515734613bc3d2d99e1199d998b17f05f80000668b8a0e7d5b67b624b142cae5ae6b0e00b59c520ec4c0100201c535a21a022810003c008b83392ca08af4302e0e80b43dc70e4b15b83e6227d5b67b42e805ae7c000b80f0023392c02281979608f4f18a539874171cd660f56914c06008051303a02d65708392b8002e03c008ce4b00842e80979608f4f18a539874171cd660f4098692d77d6914d8c10c060098b2c8051303a02d65708392b90a9f989720cf624002e03c009119fc0201c53014525a21a59a6b0227c5aa7d5b67b4b67733d89625c8000b80091142a7e2bd0c0b83a98d0f71da54d16e0f88a9e0006210a4b16c5aa7d860432e5608f4cc08d39918c9618cb808002e0ce4b0085ae7c979608f4f18a53987409869697110e0b90d718171d8002e0023390a4b16d9ee5e5823d3c6294e61d5a5c44382e0262f435c605c765b2785ae790948c6484422d2e63de04202d4a0330e00b415414adde0ecb224a74628436460741e04000b80f112339884292c6327a70d0c8bd669ac088f161860432e4cc08d39918c9618cb808002e0ce0e4245ae797591a9156e0f9a493c002296c5aa7899d6e0f8098856b9c16d718272410c0b8f20a96197939950212283b2c90f518f7224f12198e1118a10c968d42490d937898d77ccf62589720f580d9181c002e1114292d9de313b8290848a3c486638440924364de24b22e0ac98620435e84062cb233e4d3b62d5dc5d0e80b0226f0f4b04382e,
  0x1560a2070a15503d2d8031385c044613bd9e1199d731120bd11624cea35155b4b407cb3598b8a0c5f800b17f09f7ec006692ca421d5a5c44e0354382e4d61e435c605c765b27d624b10e00b0ee8a4dde45803c57db93b0293c6873bd7558d582881c285545ae8e026840f4b600c4e17011184ef67846675cc4482f4458933a8d4556d2d01f2cd662e28317e002c5fc27dfb0019a4b10aa3c293c6293b5b905c6d5783c1000c5861810cb9330234e646325863bd7558d580fca50c80a0dcaa2881c2855432e020d5ff27dfb000b90216ba380c10cb91046d33023058053258605475064745aa7d5a03d5b5c659dc34302e42d4424a74634b343cb06262e0f00b44dcc0ecb56704667cef18011594511744e0e44b00a8c4b58e34824345720fca50c80a0dcaa2881c285542e28332e0217e000d5ff27dfb0019a33a8d861600f0432e55f6e4cc08ceca18099acc96196a9f56d7190c0b90b510929d1898b913731671499c118040099f2d98d2cd0f2c0071343ca2d63560a2070a15502520d2d638d2090d15c8b8a0ccb8089f7ec00668ce00a8c87569711380d50e0b9358790d718171d96c9f5892c43802c3ba290ba256b618c808ccd2e44286137791600f15f6e4eca2009a10ef5d563560a2070a15512d638cb8089f7ec002e4d30083ca2c354e61d4d61e05c765b03e5bdc75a4534382e01802434af0144c00162008084d96a4283ba28354e61d4d61e05c735983d5a453018020144c0e80b595c20e4ae001620083c0213642e89875388a4171cd660f56914c06008051303a02d65708392b90aa1d6ba18f00a42520c09a112d638003b8d30083c3b2882bd0c0b83a02d0f71c392c56e0f9889f56da14004b03c020f15a90aa1e1810cb95823b330234e646,
  0x1676ab72512aa00062eaa62912aa000346a90bd11a5515a980044aa85c0b4a8800576a75b4b4a8800456a65a8b4a8800366a559cb4a88002eea41f4b4a880007ea307cb17f0b3a84002d2a28c4ee0a421228f12198e1102490d937882b2612c9d17a100cf934ed8b577174089bc9351d0e0b98810d0b9d58b2c90d718171d83a02d6c9c98d7283da816b9c5140bd135b0b95999181d798159aa4807a6439a4d11a54002cea10b90b9d50d718171d96c9c98d2cd0f2c16b9c5135b0b959807a659aa48002cc3da80253550535d901b8144002c1c50c40dc11cd0a5683b4c834564c34bcbd1100d11e9e575703656a000a53f868121984c0b5a7c3852deb51def5103765045505ec65df35603b5ca7656cc4524c150d001a8136aa981b69c000a51a19857047a79672e8202d01f2dd712cd6c33a7c4b67044a712e5755a83e3b8295be5d3b5b94e4953c48f5783c0aa1c585e405c705b5c62c5fc66a920003a0216243537a75046aa980006da70ef182970019fa6cec18297000dfa68501829700007a64486a60869e96001aaa601117e001769400060a5df866a92001a7a59cb66a9200111a54ed66a920005da50b466a9200039a4c293b5b93c48f5783c0aa1c585e44da910261a5a453018020144c0e80b0e4b162043635df4b29000c4e17011184ef0f4b667846675cc62dc94482f4458933a8d4556d58d582d01f2881c3bd752cd66285542e28317e002c5fc27dfb0019aa4a8a42e8958d582881c285545ae8e0261a5a453018020144c0e80b0e4b162043635df4b29062dc90f4b600c4e17011184ef67846675cc4482f4458933a8d4556d2d01f2cd662e28317e002c5fc27dfb0019a4da910a4ed6e4f123d5e0f02a8716179136a250aa3c09a10ef5d563,
  0x1525f065845656ad6c52231eb31f8165cd991f4df35825160103558f15ce13fab61eeb712eb53e5772f02150d002fcfd2b4fa11e9e1a81316ce93057c395b22052323535366a5576a71b69c001b7660a51a2b87d996115ae12595ab5b13444e0384d328e209dad480e14684bad400391982b0f81eeb7accc6ac5737cd9611595ab5b1ac88148c47a78ad3e86a04c6da715da9c00660a51a0f8128fe1eab6094d764cd557d4e0e4aa079516f8af590fc0acfb6b8e209d4d330e1324d9a9400390ac3e04bad6b111e9e31eb35cdf365845656ad6c6b2666b050d002b4fa1a81312cc93e5771a4fc23535205233fce11ecde380272f0212901d1581038db12fd7b29d5d164e816ce92a55e3057c395b2576a71b69c001b76d6b4094d5660d74a9700fc8205d75608854a0d9a94002017231eb34787c05930a7c7f48849320b4a88002947a3f868661b1ac9221f8166c0491f51e6b4c64c29f1100d124c25283851de950037516176bdf6525f02353550d001a8132d2a21b69c000a51e8fe1a198118c665eb10dd417a54585d460e1495f8c4088c3600c74a1700fc8405d73664834a8d6094d5ab9757d14b7c4131acd9a94002008c3e04a2b142666b0088c3600c74a1700fc8405d73664834a8d6094d5ab9757d0131ad9811595ab597ab0c54f08e06491501b1321440dc48035417b04530d580ec8148c8d4d4ad3e9434006a04cd9a955da9c6da7000294683e04a1195aabc3953dbd544ce3e82b1380e3f564134642b81e04004535922ad5f03c66000f8128ac048d5ab82b3edbd3f564538392b81e535922ad5f3502535c6704004544ce04c651380e134d06b8496b5f503c69366a5000f8128ac6c195ab6765cdf3525f06aa98000a51a15a65eac73112aa000,
  0x1576a7001b7661ae50844b0c2b3f5be3e5ad540393802753ccd38cca1300e13c65048045359203c663502535ebf2acf91a0133ed781acfd2f8212f538230192454051037506c150ec0525f00446a65845655f512ccf114c63057c395b223d362981d296be2a55e366a51b69c001b7661adb080d11cc4124c25683b52838565ec51de9576a70004452141b042b3f5be3e5ad540393802753ccd38cca1300e13eb95359203c663502535ebf3ed782f8212f4fc2acf91a0131ad003057c395b2366a51b69c001b76604a50ec00384f3384d329500e4e209d4d6f0e16b4f80acfd590ae0794f64cad580003904a2a8fa35ebf094d764cd51994e0e40eae5513384e0384b33dacaf5afaf07d46c4d328e209d4d6f0e16b4f80acfdaec6f42c4530d580ed5b7b5420dd4550090064fb5e08f4e4be085413fcbd3f068ae08d4d45b3a4c15f0e56c8d9a955da9c006dd98296be0507141873428d6095320d0d563d2f474feae9312f87a058460347f48849321b0124d9a9400168441b87c6b9acaf43851def52cc2650451200d65df611cc7525ea114c35603b56ded576a70019850dafaf04565df6655ef6b849518386c4c852cc21200d11eba1f51b388276b4cf384c91280e13eb9134cd53839535923fd8f03c663502535d602b01e545be2bd6416ce9395b22acf9525ea114c35603b56ded50837515402401923d392f8212f4fc3057c23535504ff1a2b8366a5576a7001b7660a53f6bb0b10370501389320d0580412f474573787a0587f489b0125af31d312f800168fe6b07c11eba0344731c49309ae1254a0e1ad7d5477bd94115971a810011b134413195497a84530d580ed5b7b55da9c00661430384fae4c2528381200d51de9114c6500376b049516176bdf6,
  0x11a01323d391acfd2f8212f6cb315815c83f5c598205293502535c670400403c6312aca2a55e3057c395b204c6b5d5f4662c71b69c366a5001b750acc3e8acad46a04cf95dc693f06da70003904b2f6cb3e8acac06a04cf95dc693f08148cbc084a4074bf4e4a74d88e0648db2491501440dd41b20a9578c15f198b1c6da70006dd4212aca088c5604c74a1720fc8405d71660814a4d4094d7afcab3e46804cfb5e06b3f483490be084a6074c34ecbd4e0a54d4a9578c15f0e56c9757d198b1cd9a946da70006dc4a236c9064914f48f4d8c6088a6074c3498a548c80ac0f95dcbc084c55f8bf3f4ad3e9480e06a04d477a48d4f8693fca9578c15f14b7c598b1c6da70006dd4212941b20d16c2ad1380e12eb53e5772f0212fcfd2b4fa1a8131a4ff50037516c451def6504550ebc65df6134d06bac623d3620d242981d296be2a55e3057c395b21b69c001b7662c746c7caf4e209c6f42c4530ce1325580ec4ab015b7b542b145b3a4e56c9adb095da9c006dd986bac6094d7640d5415000b06e0510370473428ff385320d056041314785937c7c0587badcf95dcbc084bf3f4ad3e86a04c693fd400dd45b10714315a0ed5930d473012f2f444b0c5b3a4c15f0e56c8834908f4d8a6074a5af8a95787f489b0125adb08d9a946da715da9c006dd986b942b142535d99355295c83f200175c5f25d58221528650453182265df03157e30d3b520382301952deb24540366a5001982088e51945b10253559235ebf530392acf9545be53ccd1a0133f02b1300e3ed781acfd3e5ad12cc92f821380272f53838d1b230191f2bd245401bd0b510375603b506c156cc4524c11180d16ce93057c395b223d362981d296be2a55e124c813cd16c0496b6c2366a51b69c,
  0x1094c6088d74a8c549c8205db7b38d9a9400211562f0c2202d90587d46c7f380e209c5a040e16c05739db2129b5b5ce532c4e0384db587b4752e0d131b51b13204803445b4d33b400f1984bb48ff63c6f415b7b38002f0d55299616046b62d53e5ad3f579380273002138db12fd7b394cb1380e136d603c66000bc35596129b06d6d7115957d5991adac12412011af3401119000039966c04db58456646b656ad04aae2b5633e82b000d56584a6c0fc3e2d5115991ad95ab412ab8ad58cfa0acf96b4fd5e4e009cc0084e36c4bf5ece5471b41287e059b339c7b378560405b38d020b1017007d478ff63db7b38002f0d565858129b04c6d4ab8ad58c13194fa0ac4e038f96b4fd5e44d340e009cc0085ae124e36c4bf5edb1488e5471b41287e059b339c7b378560407d4785bb45300d1ad3192f2f44bb48ff63c6f415b7b38002f0d55299616132116d30d12f2f533b40440344730449321480e1b012547b3daf485314787c0587f470e409ce36c5b4129b339c7b378560405bb45ad33ce1325b7b38005286e3f9961604bb48496bd216c4c81f0161200d1ed1d114bd4b8344ced011cc15203851ecf4c5c04002c40ce31fce00014a1b8fe659ac16ed10ed5b4315930c700504403473428492fd5da9c001b8464ced00d12f475332fc7a058480347d4844731dae125b17dd98115957bc4530000659ac1f93051ecf18c0e0104aafc1119cd6094d5b34fb5e0be084bd3f0ab3e46804c6b40142b30131ad98b1ce56c8c15f0d9a946da70006dece074a54d4a74908c0648205c914f4854a0c6088c5605720fd71660814a4a9579757d08f4fcc35f5460e1497a942b314b7c598b1c006dcd5b34172152820d24318222981d30d3b29535230192454051037504ff,
  0x1378f95ddb1b94693f000294bd66057b9ab23fce11ecde1581016ee4665f7164e86d04a6cd5c6dece000a51a1b1b95c04c29f4002c3fd8f3502535d965503a55ce640ce354d59124c8665f72d2a2366a5000a51a1b116ee4b847f48849321b0125afb89ad33c4ab8000238a9b8ec451def510376504550ebc65df65053e20d2a6646b0480403c6312ae0044673582535529202d930d3b2f538230192453755d5b21525366a50008e2a5afb8ac451cc0510371100d50ded11cc45683b566df5053e1c50620d2a4059015ce45483a555966646b0480403c6312ae0044673582535529202d930d3b2f538230192453755d5b21525576a7366a50008e2a47e122e1b1147301440dc44035437b4473115a0ed59b7d997dc49321b0b787fb75414f871418834a90164057391520e955658d6094d54a480b64c34ecbd4e08c064914dc854955756d5da9cd9a9400238a912ae00587b4747db712e0d133429312f872050460346f42c4530c001c1001587e12159b7c3b5650b56cc41b8141180d114c61cd0a124bf6b0494cadc6bd211f0161eeda1c506405901fedd576a7000bc35c56129b0b784a6cdb06d4e8382db160103951c16ce06dece000bc35c561287fb742c3fdbf40ce34b834168104c51e164df00100159321f6dc084c15e4bf3f4fc0ac6a04cf9588693e4aaafcfb6b8e209c6da70002f0d7128e0392db3f4be0846a04cc15e4693e4fc0acaaafcf96f0fb6b94c0e4e209d51338e532c4e0384d341ae125ad480e14694f64c6da70002f0d7129b01eeda0587d46c7f380e209c5a040e16c05739ce532c7b481b21284e039ac125b5b5c4db59b17dd98115957bd460e1af31d4930446b604bb4859395540e9977cd53654ff63c6f4140f19972acd4b5fcd4,
  0x1115957bc453005739db2129b5574a6074a5ba0a9b8d99bac7141901640d6094d5bb95da9cd9a95b7b380023947bc0c45683b1180d566df124c86c2de1fedd15ce72f57a6c84a6d55d2981d296e82a6e31c5064059035825356ee576a7366a56dece0008e1104abbc273951c38cca1f8161300e1ed2012ccf13c656b2bd048046bdf60446a65845655ef114c051ac45103750eec1f4df1601016ce65583a54d951bd0503c6620d245555a15ce7385b06c84a6d55d2981d296e82a6e3666eb506ed6dece0008e356ee084c14e8bf3f4900646a04c8d4f8693fcbd5e9b2129b5574a6074a5ba0a9b8c6da71b7b380023941bb4273951c38cca1f8161300e1ed2012ccf6b2bd114c35603b13eb96bebc56ded385b0666eb03c661bd051f4df1601016ce65583a54d955555a15ce76c84a6d55d2981d296e82a6e3576a76dece0008e35543bb0131a4ff1acfd500372f82150dea515403053a520382401951d7d2353b30ae93502535eea5d5f452df120d242f57a6c84a6d55d2981d296e82a6e31b69c366a56dece0008e666eb18c0e0104ab781119c5739cbd5e8131adb17dc006cd9935eea088c5604c74a1720fc8405d71660814a40020974308d5ba6d23fd8f1bd053502535c670400465df003c635203812ab052df104c6b662e711cc45683b565ec51de95003750d002b4fa1a8133e5771a4fc2f0212fd7b164e85154031d3d3053a6d04a240196cd5c2353520523366a5576a71b69c6dece0008e296e8b484aad997ac54b3087b47448a7d2e0d131701000b133b40ff63c6f414d4094d7659540e9573990338c5a04057b9953564593a1b4129b3570693f0f95dcb4a88d9a95b7b3800294c62f446662e70587d4847f471ae124e4b2dad33c4aad8ff3847b,
  0x133c0012cd5bfeb3318225cdf330d7d65ad25183852deb51037505ec5603b56cc4524c13fce1164df1f0161ecde15afd1fef61bd0520529316f450ef5576a70004b35447bfab35cdf33182265acf30d7d5183852deb51037505ec5603b56cc4524c14c4be11afc205293502535efb665f7124c86c0496befa6b4cf1fef6316f450ef5576a7366a50004b15afd2f52ebe444034001584835446bf0c0518381100d525f052d7f11cc465845318225683b655f230d80566df5c2f74059020d2a1c506316f4576a70007e15848660d7bec45655f26646b5c2f70480420d2a0446735825356f94bd1d1e81665df61f52111cc703c631fef6366a50004b159afbe81d2955c2a55b6c84a5583a6d4e8554e51601016ce34082c405c04c0344ced054d953fd8f1bd0529ef26dece000561192e356f93a058041b41285b38db3571020b0a407501700a9495300d08405d33b40ff63c814a46f414d4094d7bddb7b38a7bc8d9a9400158464b97020af8040593a05b399b4129560e9b357153564a4074a94948405c81498c2088c7609740fd7366555659b7b38a7bc8c5bd00015970208d7bdd825d03f318225c5f230d266504520017666ea5cd9920d2a35825355955483a55d5b21525554e52a01d160102955c15ce76c84a65df66d5b16b849388276c5223951c16ce0384c96b4cf316f4366a529ef26dece0004b1fef64fc8ebc40050ef54f08ebc400316f44e48ebc4002fef34d88ebc40029ef2125ad33db14884abbc7eb7c4530c49309580ed4a0e1afaf15b7b5497a9420dd45b1147bc10164071418d6094d5bb941bb599bac5739db2129b557483490a6074a5ba0a9b8d5da9cd9a95b7b380023af13115a0ec4603559b7c7f48849321b0125ad33c4abbdaf7d996,
  0x100153c4192353090014dc3d8f35309000ffc395f35309000abc35293530900081c3105353090006fc2c66353090000fc2825366a535f08000d4c25f7662fb6c04915ce16b4c63f82c1100d40dc11fd1f124bf4c8346bd214c51e1f3074bf0411f0140590000d7c20de1e81615afb665f71fd22124c86c306000d71f307129b53a1b35e858040bcb7857391520e95756ca8074a548c80accc6088c35f5460e05b3814b3087e058480347b48045319ac125af7d9497c196c0d99c141119d556597366447c05b7b384bc00a7bc8c5bd00035c7c6c3060384d3404f32dae124e409dad480e14687a0587f3805a04057391520e95756ca8074a548c80accc6088e36c4593a0c3601b4129700fdb3ba9757d155659736644bc00a7bc8c5bd1b7b380035c7c6c199c15f05203865b03665f45d03f5c58051d7d3082231eb3205232901d2a55b5583a54ce415b026c4c852cc21200d114bd04467555965cd9911f01316f429ef2000d74bf040384f1944db58120100f1a5941144bc0000041b066196c0c4a6d4e86cd7a160102f2de6c4c81200d114bd11f0116ce34082c3fdbf405906dece12f00000d74bc56c084a6d4e86cd7a160102f2dd16ce31f8164082c1f6dc3fdbf1ed1d15ce44b8345483a4cd0a55d5b1c8142a01d1bd0b2962c5603b56cc4524c14c4be1c50640590555965cd996dece12f0029ef250ef52d2a2576a7000d711f010dd4585d49305413fcc7acc4603468b948d4d48148c452f4a40752e0d0a956d33705560e9020b1736655565901640d6094d5bfc49321b0125af485314787c05953390ff3847b37856bf47fbd9ad33d43bd4a7bc8d9a940012f000d12f2f533b404403447bf86f4153147849321b0125af4847c0587b37856bf47fbd9ad,
  0x43750ef5507295172d0032e85cc7c7549c648dca0005172d0e149c6547c9c0052b2c3344cc980053f2b3284cc980038f2ab0549c6445c8c00507294ecc2c880023728c4999c840051f270384bc004fc8000133267d5acc7c0065725481acc7c001ef24319acc7c0011723088c5bd0c7c740030b221ac12c70006672119412c700013f20125b1c51afc6c006b31f0fd71c4573c68005d31eacc81c3173c680031f1d0100fc2811c600004b1c7d996c5c006bf1b7cd96c5c005cf1a7c196c5c00527191a996c5c000471831dae12446be5ad4812f4747a0587f3805a04059395540e87d46d5756ce209ca8074e16c0a55705739db2129b5b5cbdc58e532c131944e0384db59b1c50d4c2553c40a7bc9b7b384bc000fc280065b173e8acab86a04cf95dc693f04bc00d4c246da7000048bdc5aad3e5772b4fa2f2d71a8136d04a1a4ff6cce7650455003715afc665f1515eb124c26c71412f00353091b69c6dece50ef5001961194bc551e4c0341f0164bcbd1ecde1100d4ced015afc11cc1523131fd22124c81bf0b35309001b1c511e1f0164c0341ecde4ced015afc11cc44bcbd5683b112c1565ec50037515eb52838124c81fd2251f12665f71bf0b35309576a750ef5001b1523137cd72acd96114c6089957bcc35f481c30c5bd00066147c49983530900171c459535309
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 4 36) ((List.range 507).map (fun i => i + 1)) 10 cert = true := by
  decide +kernel

theorem edge_ok : (4, 36) ∈ E0 ∨ (36, 4) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_27896

open PEqualNP.Outside.L_lib_27896

theorem PEqualNP.Outside.L_lib_27896 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 9), (0, 15), (0, 59), (0, 64), (1, 51), (1, 59), (1, 62), (1, 64), (2, 12), (2, 35), (2, 67), (3, 10), (3, 51), (3, 59), (3, 60), (4, 26), (4, 29), (4, 36), (5, 34), (5, 39), (5, 40), (5, 66), (6, 39), (6, 40), (6, 51), (6, 62), (7, 22), (7, 38), (7, 48), (7, 52), (8, 10), (8, 26), (8, 36), (9, 44), (9, 65), (9, 68), (10, 33), (10, 58), (11, 50), (11, 54), (11, 57), (11, 71), (12, 37), (12, 55), (12, 71), (13, 25), (13, 46), (13, 48), (13, 63), (14, 20), (14, 42), (14, 56), (14, 72), (15, 36), (15, 68), (16, 24), (16, 36), (16, 49), (17, 28), (17, 31), (17, 53), (17, 70), (18, 35), (18, 50), (18, 57), (19, 48), (19, 52), (19, 60), (19, 63), (20, 37), (20, 50), (20, 71), (21, 27), (21, 32), (21, 35), (22, 43), (22, 63), (22, 69), (23, 27), (23, 31), (23, 32), (23, 53), (24, 43), (24, 44), (24, 65), (25, 38), (25, 60), (25, 69), (26, 30), (26, 58), (27, 56), (27, 72), (28, 35), (28, 41), (29, 30), (29, 35), (29, 45), (29, 57), (30, 34), (30, 39), (31, 41), (31, 72), (32, 54), (32, 61), (33, 36), (33, 60), (34, 45), (34, 49), (35, 42), (35, 55), (35, 56), (35, 61), (36, 40), (36, 43), (36, 62), (36, 64), (36, 66), (36, 70), (37, 41), (37, 72), (38, 47), (38, 63), (39, 58), (41, 55), (42, 50), (44, 59), (44, 60), (45, 65), (45, 68), (46, 47), (46, 52), (46, 60), (47, 48), (47, 69), (49, 65), (49, 66), (51, 58), (52, 69), (53, 54), (53, 57), (54, 67), (61, 67), (67, 71), (68, 70)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 4 36 edge_ok _ 10 cert cert_ok

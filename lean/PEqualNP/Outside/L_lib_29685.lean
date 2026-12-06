import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29685_aux

abbrev Cl := Finset (ℕ × Bool)
abbrev Rows := Finset (Fin 576)

def graph := (List.range (16*36)).map fun (v : ℕ) =>
  ((v / 36) * 36 + (v % 36 + 1) % 36) ::
    ((if (v % 36) % 2 = 0 ∧ v / 36 + 1 < 16 then [v + 36] else []) ++
     (if (v % 36) % 2 = 1 ∧ 1 ≤ v / 36 then [v - 36] else []))

def tail (i : Fin 576) : Finset ℕ := (graph.getD i []).toFinset
def supp (i : Fin 576) : Finset ℕ := insert (i:ℕ) (tail i)
def units (a : ℕ → Bool) := a 0 = true ∧ a 1 = false
def rowOK (a : ℕ → Bool) (i : Fin 576) := ∃ y ∈ tail i, a y = a i
def models (a : ℕ → Bool) (S : Rows) := units a ∧ ∀ i ∈ S, rowOK a i
def satCl (a : ℕ → Bool) (C : Cl) := ∃ p ∈ C, a p.1 = p.2
def entails (S : Rows) (C : Cl) := ∀ a, models a S → satCl a C
def small (C : Cl) := ∃ S : Rows, S.card ≤ 36 ∧ entails S C

def mdl (d x : ℕ) : Bool :=
  if Nat.ble 1 (d % 36) then (Nat.blt (d / 36) (x / 36) || Nat.beq (x % 36) 0 || Nat.blt (d % 36) (x % 36))
  else (Nat.ble (x / 36) (d / 36) && (Nat.ble (x % 36) (d % 36) || Nat.blt 34 (x % 36)))

def succL (v : ℕ) : List ℕ :=
  ((v / 36) * 36 + (v % 36 + 1) % 36) ::
    ((if (v % 36) % 2 = 0 ∧ v / 36 + 1 < 16 then [v + 36] else []) ++
     (if (v % 36) % 2 = 1 ∧ 1 ≤ v / 36 then [v - 36] else []))

def rowB (a : ℕ → Bool) (i : ℕ) : Bool := (succL i).any (fun y => a y == a i)

def holeB (d : ℕ) : Bool := decide (d < 73 ∧ d / 36 < 15 ∧ d % 2 = 0)

def chk : Bool := (List.range 73).all (fun d => !(holeB d) ||
  (mdl d 0 && !(mdl d 1) && (List.range 576).all (fun i => Nat.beq i d || rowB (mdl d) i)))

set_option maxRecDepth 100000 in
theorem chk_true : chk = true := by decide +kernel

theorem tail_succL (i : Fin 576) : tail i = (succL i.val).toFinset := by
  simp [tail, graph, succL, List.getD_eq_getElem?_getD, i.isLt]

theorem rowB_sound (a : ℕ → Bool) (i : Fin 576) (h : rowB a i.val = true) : rowOK a i := by
  unfold rowOK
  rw [tail_succL]
  obtain ⟨y, hy, he⟩ := List.any_eq_true.mp h
  exact ⟨y, List.mem_toFinset.mpr hy, beq_iff_eq.mp he⟩

def holes : Rows := Finset.univ.filter (fun i : Fin 576 => i.val < 73 ∧ i.val / 36 < 15 ∧ i.val % 2 = 0)

set_option maxRecDepth 100000 in
theorem holes_card : holes.card = 37 := by decide +kernel

theorem sourceModel (S : Rows) (hs : S.card ≤ 36) : ∃ a, models a S := by
  have hsize := holes_card
  obtain ⟨d, hd, hds⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := holes) (by omega)
  have hdp := (Finset.mem_filter.mp hd).2
  have hall := List.all_eq_true.mp chk_true d.val (List.mem_range.mpr hdp.1)
  have hb : holeB d.val = true := decide_eq_true hdp
  rw [hb] at hall
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hall
  obtain ⟨⟨h0, hT⟩, hrows⟩ := hall
  refine ⟨mdl d.val, ⟨h0, by simpa using hT⟩, fun i hi => ?_⟩
  have hne : i ≠ d := fun he => hds (he ▸ hi)
  have hr := List.all_eq_true.mp hrows i.val (List.mem_range.mpr i.isLt)
  rcases (Bool.or_eq_true _ _).mp hr with h | h
  · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h)) hne
  · exact rowB_sound _ i h

theorem consequence (S T : Rows) (A B : Cl) (x : ℕ)
    (ha : entails S A) (hb : entails T B) :
    entails (S ∪ T) (A.erase (x,true) ∪ B.erase (x,false)) := by
  intro a h
  have l := ha a ⟨h.1, fun i hi => h.2 i (Finset.mem_union_left _ hi)⟩
  have r := hb a ⟨h.1, fun i hi => h.2 i (Finset.mem_union_right _ hi)⟩
  cases hx : a x with
  | false =>
    obtain ⟨p,hp,he⟩ := l
    exact ⟨p, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by rintro rfl; simp_all, hp⟩), he⟩
  | true =>
    obtain ⟨p,hp,he⟩ := r
    exact ⟨p, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by rintro rfl; simp_all, hp⟩), he⟩

def HallBound := ∀ S : Rows, 37 ≤ S.card → S.card ≤ 72 →
  S.card + 5 ≤ (S.biUnion supp \ {0,1}).card

def Peel := ∀ (S : Rows) (P : Finset ℕ), S.Nonempty → S.card ≤ (S.biUnion supp \ P).card →
    ∃ T : Rows, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → ℕ, Function.Injective m ∧
      ∀ i : T, m i ∈ supp i ∧ m i ∉ P ∧ ∀ j ∈ S \ T, m i ∉ supp j

def Repair := ∀ (T : Rows) (m : T → ℕ), Function.Injective m → (∀ i : T, m i ∈ supp i) →
  ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range m → b x = a x) ∧ ∀ i ∈ T, rowOK b i

set_option maxRecDepth 100000 in
theorem compress (hall : HallBound) (peel : Peel) (repair : Repair)
    (S : Rows) (C : Cl) (hwidth : C.card ≤ 5) (hsize : S.card ≤ 72) (h : entails S C) :
    small C := by
  classical
  let pool := S.powerset.filter (fun T => entails T C)
  have hS : S ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, h⟩
  obtain ⟨U,hU,hmin⟩ := Finset.exists_min_image pool Finset.card ⟨S,hS⟩
  have hu := (Finset.mem_filter.mp hU).2
  have sub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  by_cases sz : U.card ≤ 36
  · exact ⟨U, sz, hu⟩
  have ne : U.Nonempty := Finset.card_pos.mp (by omega)
  let V := C.image Prod.fst
  let P : Finset ℕ := {0,1} ∪ V
  have hb := hall U (by omega) ((Finset.card_le_card sub).trans hsize)
  have hv : V.card ≤ 5 := Finset.card_image_le.trans hwidth
  have bound : U.card ≤ (U.biUnion supp \ P).card := by
    have eqn : U.biUnion supp \ P = (U.biUnion supp \ {0,1}) \ V := by ext; simp [P]; tauto
    rw [eqn]
    have := Finset.le_card_sdiff V (U.biUnion supp \ {0,1})
    omega
  obtain ⟨T,ht,htU,m,hm,hmate⟩ := peel U P ne bound
  have keep : entails (U \ T) C := by
    intro a ha
    obtain ⟨b,hfix,hgood⟩ := repair T m hm (fun i => (hmate i).1) a
    have fixed (x : ℕ) (hx : x ∈ P) : b x = a x := hfix _ (by
      rintro ⟨i,rfl⟩
      exact (hmate i).2.1 hx)
    have keepRow (j : Fin 576) (hj : j ∈ U \ T) (y : ℕ) (hy : y ∈ supp j) : b y = a y := by
      apply hfix
      rintro ⟨i,rfl⟩
      exact (hmate i).2.2 j hj hy
    have modB : models b U := by
      refine ⟨⟨(fixed 0 (by simp [P])).trans ha.1.1, (fixed 1 (by simp [P])).trans ha.1.2⟩,?_⟩
      intro j hj
      by_cases jt : j ∈ T
      · exact hgood j jt
      · have hj' := Finset.mem_sdiff.mpr ⟨hj,jt⟩
        obtain ⟨y,hy,hey⟩ := ha.2 j hj'
        exact ⟨y,hy,(keepRow j hj' y (Finset.mem_insert_of_mem hy)).trans
          (hey.trans (keepRow j hj' j (Finset.mem_insert_self ..)).symm)⟩
    obtain ⟨p,hp,he⟩ := hu b modB
    exact ⟨p,hp,(fixed p.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))).symm.trans he⟩
  have hp : U \ T ∈ pool := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans sub), keep⟩
  have hle := hmin _ hp
  have hlt : (U \ T).card < U.card := by
    rw [Finset.card_sdiff_of_subset htU]
    have := Finset.card_pos.mpr ht
    have := Finset.card_le_card htU
    omega
  omega

def inputList : List Cl :=
  ([{(0,true)}, {(1,false)}] : List Cl) ++
    (List.range graph.length).map (fun w =>
      insert (w,false) ((graph.getD w []).toFinset.image (fun y => (y,true)))) ++
    (List.range graph.length).map (fun w =>
      insert (w,true) ((graph.getD w []).toFinset.image (fun y => (y,false))))

theorem small_inputs : ∀ D ∈ inputList, small D := by
  intro D hd
  simp only [inputList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hd
  have gl : graph.length = 576 := by simp [graph]
  rcases hd with ((rfl | rfl) | ⟨w,hw,rfl⟩) | ⟨w,hw,rfl⟩
  · exact ⟨∅, by simp, fun a h => ⟨(0,true), by simp, h.1.1⟩⟩
  · exact ⟨∅, by simp, fun a h => ⟨(1,false), by simp, h.1.2⟩⟩
  · let i : Fin 576 := ⟨w, by omega⟩
    refine ⟨{i}, by simp, ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | false => exact ⟨(w,false), Finset.mem_insert_self .., hw'⟩
    | true => exact ⟨(y,true), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩
  · let i : Fin 576 := ⟨w, by omega⟩
    refine ⟨{i}, by simp, ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | true => exact ⟨(w,true), Finset.mem_insert_self .., hw'⟩
    | false => exact ⟨(y,false), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩

theorem finish (hall : HallBound) (peel : Peel) (repair : Repair) :
    ¬ (∀ R : Cl → Prop, (∀ D ∈ inputList, R D) →
      (∀ (C1 C2 : Cl) (x : ℕ), R C1 → R C2 → (x,true) ∈ C1 → (x,false) ∈ C2 →
        (¬ ∃ y : ℕ, (y,true) ∈ C1.erase (x,true) ∪ C2.erase (x,false) ∧
          (y,false) ∈ C1.erase (x,true) ∪ C2.erase (x,false)) →
        (C1.erase (x,true) ∪ C2.erase (x,false)).card ≤ 5 →
        R (C1.erase (x,true) ∪ C2.erase (x,false))) → R ∅) := by
  intro der
  have h := der small small_inputs (by
    rintro A B x ⟨S,hs,ha⟩ ⟨T,ht,hb⟩ _ _ _ hw
    apply compress hall peel repair (S ∪ T) _ hw _ (consequence S T A B x ha hb)
    exact (Finset.card_union_le S T).trans (by omega))
  obtain ⟨S,hs,he⟩ := h
  obtain ⟨a,ha⟩ := sourceModel S hs
  obtain ⟨p,hp,_⟩ := he a ha
  exact Finset.notMem_empty p hp

section HallCopy
open Finset

universe u v

namespace HallMarriageTheorem

variable {ι : Type u} {α : Type v} [DecidableEq α] {t : ι → Finset α}

section Fintype

variable [Fintype ι]

theorem hall_cond_of_erase {x : ι} (a : α)
    (ha : ∀ s : Finset ι, s.Nonempty → s ≠ univ → s.card < (s.biUnion t).card)
    (s' : Finset { x' : ι | x' ≠ x }) : s'.card ≤ (s'.biUnion fun x' => (t x').erase a).card := by
  have := Classical.decEq ι
  specialize ha (s'.image fun z => z.1)
  rw [image_nonempty, Finset.card_image_of_injective s' Subtype.coe_injective] at ha
  by_cases! he : s'.Nonempty
  · have ha' : s'.card < (s'.biUnion fun x => t x).card := by
      convert ha he fun h => by simpa [← h] using mem_univ x using 2
      ext x
      simp only [mem_image, mem_biUnion, SetCoe.exists, exists_and_right,
        exists_eq_right]
    rw [← erase_biUnion]
    by_cases hb : a ∈ s'.biUnion fun x => t x
    · rw [card_erase_of_mem hb]
      exact Nat.le_sub_one_of_lt ha'
    · rw [erase_eq_of_notMem hb]
      exact Nat.le_of_lt ha'
  · subst s'
    simp

theorem hall_hard_inductive_step_A {n : ℕ} (hn : Fintype.card ι = n + 1)
    (ht : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card)
    (ih :
      ∀ {ι' : Type u} [Fintype ι'] (t' : ι' → Finset α),
        Fintype.card ι' ≤ n →
          (∀ s' : Finset ι', s'.card ≤ (s'.biUnion t').card) →
            ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x)
    (ha : ∀ s : Finset ι, s.Nonempty → s ≠ univ → s.card < (s.biUnion t).card) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (hn.symm ▸ Nat.succ_pos _)
  have := Classical.decEq ι
  let x := Classical.arbitrary ι
  have tx_ne : (t x).Nonempty := by
    rw [← Finset.card_pos]
    calc
      0 < 1 := Nat.one_pos
      _ ≤ (Finset.biUnion {x} t).card := ht {x}
      _ = (t x).card := by rw [Finset.singleton_biUnion]
  choose y hy using tx_ne
  let ι' := { x' : ι | x' ≠ x }
  let t' : ι' → Finset α := fun x' => (t x').erase y
  have card_ι' : Fintype.card ι' = n :=
    calc
      Fintype.card ι' = Fintype.card ι - 1 := Set.card_ne_eq _
      _ = n := by rw [hn, Nat.add_succ_sub_one, add_zero]
  rcases ih t' card_ι'.le (hall_cond_of_erase y ha) with ⟨f', hfinj, hfr⟩
  refine ⟨fun z => if h : z = x then y else f' ⟨z, h⟩, ?_, ?_⟩
  · rintro z₁ z₂
    have key : ∀ {x}, y ≠ f' x := by
      intro x h
      simpa [t', ← h] using hfr x
    by_cases h₁ : z₁ = x <;> by_cases h₂ : z₂ = x <;>
      simp [h₁, h₂, hfinj.eq_iff, key, key.symm]
  · intro z
    simp only
    split_ifs with hz
    · rwa [hz]
    · specialize hfr ⟨z, hz⟩
      rw [mem_erase] at hfr
      exact hfr.2

theorem hall_cond_of_restrict {ι : Type u} {t : ι → Finset α} {s : Finset ι}
    (ht : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card) (s' : Finset (s : Set ι)) :
    s'.card ≤ (s'.biUnion fun a' => t a').card := by
  classical
    rw [← card_image_of_injective s' Subtype.coe_injective]
    convert ht (s'.image fun z => z.1) using 1
    apply congr_arg
    ext y
    simp

theorem hall_cond_of_compl {ι : Type u} {t : ι → Finset α} {s : Finset ι}
    (hus : s.card = (s.biUnion t).card) (ht : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card)
    (s' : Finset (sᶜ : Set ι)) : s'.card ≤ (s'.biUnion fun x' => t x' \ s.biUnion t).card := by
  have := Classical.decEq ι
  have disj : Disjoint s (s'.image fun z => z.1) := by
    simp only [disjoint_left, not_exists, mem_image, SetCoe.exists, exists_and_right,
      exists_eq_right]
    intro x hx hc _
    exact absurd hx hc
  have : s'.card = (s ∪ s'.image fun z => z.1).card - s.card := by
    simp [disj, card_image_of_injective _ Subtype.coe_injective]
  rw [this, hus]
  refine (Nat.sub_le_sub_right (ht _) _).trans ?_
  rw [← card_sdiff_of_subset]
  · gcongr
    intro t
    simp only [mem_biUnion, mem_sdiff, not_exists, mem_image, and_imp, mem_union,
      exists_imp]
    rintro x (hx | ⟨x', hx', rfl⟩) rat hs
    · exact False.elim <| (hs x) <| And.intro hx rat
    · use x', hx', rat, hs
  · apply biUnion_subset_biUnion_of_subset_left
    apply subset_union_left

theorem hall_hard_inductive_step_B {n : ℕ} (hn : Fintype.card ι = n + 1)
    (ht : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card)
    (ih :
      ∀ {ι' : Type u} [Fintype ι'] (t' : ι' → Finset α),
        Fintype.card ι' ≤ n →
          (∀ s' : Finset ι', s'.card ≤ (s'.biUnion t').card) →
            ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x)
    (s : Finset ι) (hs : s.Nonempty) (hns : s ≠ univ) (hus : s.card = (s.biUnion t).card) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  have := Classical.decEq ι
  rw [Nat.add_one] at hn
  have card_ι'_le : Fintype.card s ≤ n := by
    apply Nat.le_of_lt_succ
    calc
      Fintype.card s = s.card := Fintype.card_coe _
      _ < Fintype.card ι := (card_lt_iff_ne_univ _).mpr hns
      _ = n.succ := hn
  let t' : s → Finset α := fun x' => t x'
  rcases ih t' card_ι'_le (hall_cond_of_restrict ht) with ⟨f', hf', hsf'⟩
  set ι'' := (s : Set ι)ᶜ
  let t'' : ι'' → Finset α := fun a'' => t a'' \ s.biUnion t
  have card_ι''_le : Fintype.card ι'' ≤ n := by
    simp_rw [ι'', ← Nat.lt_succ_iff, ← hn, ← Finset.coe_compl, coe_sort_coe]
    rwa [Fintype.card_coe, card_compl_lt_iff_nonempty]
  rcases ih t'' card_ι''_le (hall_cond_of_compl hus ht) with ⟨f'', hf'', hsf''⟩
  have f''_notMem_biUnion : ∀ (x'') (hx'' : x'' ∉ s), f'' ⟨x'', hx''⟩ ∉ s.biUnion t := by
    intro x'' hx''
    have h := hsf'' ⟨x'', hx''⟩
    rw [mem_sdiff] at h
    exact h.2
  have im_disj :
      ∀ (x' x'' : ι) (hx' : x' ∈ s) (hx'' : x'' ∉ s), f' ⟨x', hx'⟩ ≠ f'' ⟨x'', hx''⟩ := by
    grind
  refine ⟨fun x => if h : x ∈ s then f' ⟨x, h⟩ else f'' ⟨x, h⟩, ?_, ?_⟩
  · refine hf'.dite _ hf'' (@fun x x' => im_disj x x' _ _)
  · intro x
    simp only
    split_ifs with h
    · exact hsf' ⟨x, h⟩
    · exact sdiff_subset (hsf'' ⟨x, h⟩)

end Fintype

variable [Finite ι]

theorem hall_hard_inductive (ht : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  cases nonempty_fintype ι
  generalize hn : Fintype.card ι = m
  induction m using Nat.strongRecOn generalizing ι with | ind n ih => _
  rcases n with (_ | n)
  · rw [Fintype.card_eq_zero_iff] at hn
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  · have ih' : ∀ (ι' : Type u) [Fintype ι'] (t' : ι' → Finset α), Fintype.card ι' ≤ n →
        (∀ s' : Finset ι', s'.card ≤ (s'.biUnion t').card) →
        ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x := by
      intro ι' _ _ hι' ht'
      exact ih _ (Nat.lt_succ_of_le hι') ht' _ rfl
    by_cases! h : ∀ s : Finset ι, s.Nonempty → s ≠ univ → s.card < (s.biUnion t).card
    · refine hall_hard_inductive_step_A hn ht (@fun ι' => ih' ι') h
    · rcases h with ⟨s, sne, snu, sle⟩
      exact hall_hard_inductive_step_B hn ht (@fun ι' => ih' ι')
        s sne snu (Nat.le_antisymm (ht _) sle)

end HallMarriageTheorem

theorem hallFinite {ι α : Type*} [Finite ι]
    [DecidableEq α] (t : ι → Finset α) :
    (∀ s : Finset ι, s.card ≤ (s.biUnion t).card) ↔
      ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  constructor
  · exact HallMarriageTheorem.hall_hard_inductive
  · rintro ⟨f, hf₁, hf₂⟩ s
    rw [← card_image_of_injective s hf₁]
    apply card_le_card
    intro
    rw [mem_image, mem_biUnion]
    rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, hf₂ x⟩

end HallCopy


theorem peelRows {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (S : Finset ι) (N : ι → Finset V) (P : Finset V)
    (hne : S.Nonempty) (hs : S.card ≤ (S.biUnion N \ P).card) :
    ∃ T : Finset ι, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → V,
      Function.Injective m ∧ ∀ i : T, m i ∈ N i ∧ m i ∉ P ∧
        ∀ j ∈ S \ T, m i ∉ N j := by
  classical
  let U (A : Finset ι) := A.biUnion N \ P
  let deficit (A : Finset ι) : ℤ := (A.card : ℤ) - ((U A).card : ℤ)
  let proper := S.powerset.filter (· ≠ S)
  have he : ∅ ∈ proper := by simp [proper, hne.ne_empty.symm]
  obtain ⟨A, ha, hmax⟩ := proper.exists_max_image deficit ⟨∅, he⟩
  obtain ⟨haS', hne'⟩ := Finset.mem_filter.mp ha
  have haS := Finset.mem_powerset.mp haS'
  have hmax' (B : Finset ι) (hB : B ⊆ S) : deficit B ≤ deficit A := by
    by_cases e : B = S
    · subst B
      have h0 := hmax ∅ he
      have : deficit ∅ = 0 := by simp [deficit, U]
      have : deficit S ≤ 0 := by dsimp [deficit, U]; omega
      omega
    · exact hmax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, e⟩)
  let T := S \ A
  have ht : T.Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    exact fun h => hne' (Finset.Subset.antisymm haS h)
  let Q (i : T) := (N i \ P) \ U A
  have hall (X : Finset T) : X.card ≤ (X.biUnion Q).card := by
    let B := X.image Subtype.val
    have hb : B ⊆ T := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hi h => (Finset.mem_sdiff.mp (hb h)).2 hi
    have hsB : A ∪ B ⊆ S := Finset.union_subset haS (fun _ h => (Finset.mem_sdiff.mp (hb h)).1)
    have hr := hmax' (A ∪ B) hsB
    have hc := Finset.card_union_of_disjoint hdisj
    have hcb : B.card = X.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hu : U A ⊆ U (A ∪ B) := by
      intro v hv
      obtain ⟨hh,hp⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hh
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_union_left _ hj,hv⟩,hp⟩
    have hdiff : U (A ∪ B) \ U A = X.biUnion Q := by
      ext v
      simp only [U, Q, B, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image]
      aesop
    have hadd := Finset.card_sdiff_add_card_eq_card hu
    rw [hdiff] at hadd
    dsimp only [deficit] at hr
    omega
  obtain ⟨m,hm,hq⟩ := (hallFinite Q).mp hall
  refine ⟨T, ht, Finset.sdiff_subset, m, hm, ?_⟩
  intro i
  obtain ⟨hp, ha⟩ := Finset.mem_sdiff.mp (hq i)
  obtain ⟨hn,hp⟩ := Finset.mem_sdiff.mp hp
  refine ⟨hn,hp,?_⟩
  intro j hj hv
  have hjA : j ∈ A := by
    obtain ⟨hjS,hjt⟩ := Finset.mem_sdiff.mp hj
    by_contra h
    exact hjt (Finset.mem_sdiff.mpr ⟨hjS,h⟩)
  exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j,hjA,hv⟩,hp⟩)


theorem repair {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (head : ι → ℕ) (tail : ι → Finset ℕ)
    (nonempty : ∀ i ∈ T, (tail i).Nonempty)
    (f : T → ℕ) (inj : Function.Injective f)
    (incident : ∀ i : T, f i ∈ insert (head i) (tail i)) (a : ℕ → Bool) :
    ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range f → b x = a x) ∧
      ∀ i ∈ T, ∃ y ∈ tail i, b y = b (head i) := by
  classical
  let neighbor (i : T) := (nonempty i i.property).choose
  let dest (i : T) := if f i = head i then neighbor i else head i
  let step (x : ℕ) := if h : x ∈ Set.range f then dest h.choose else x
  have atMate (i : T) : step (f i) = dest i := by
    have h : f i ∈ Set.range f := ⟨i, rfl⟩
    simp only [step, dite_eq_left h]
    rw [inj h.choose_spec]
  let good (x : ℕ) := ∃ n : ℕ, step^[n] x ∉ Set.range f ∧ a (step^[n] x) = true
  let b (x : ℕ) := decide (good x)
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    have eqstep : step x = x := dite_eq_right hx
    have eqiter (n : ℕ) : step^[n] x = x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply, eqstep, ih]
    have hgood : good x ↔ a x = true := by
      constructor
      · rintro ⟨n, _, h⟩
        simpa only [eqiter] using h
      · exact fun h => ⟨0, hx, h⟩
    simp [b, hgood]
  · have same (i : T) : b (f i) = b (dest i) := by
      rw [← atMate]
      suffices good (f i) ↔ good (step (f i)) by simp only [b, this]
      constructor
      · rintro ⟨n, hn, ha⟩
        cases n with
        | zero => exact False.elim (hn ⟨i, rfl⟩)
        | succ n => exact ⟨n, hn, ha⟩
      · rintro ⟨n, hn, ha⟩
        exact ⟨n+1, hn, ha⟩
    intro row hr
    let i : T := ⟨row, hr⟩
    rcases eq_or_ne (f i) (head i) with h | h
    · refine ⟨neighbor i, (nonempty i i.property).choose_spec, ?_⟩
      simpa only [dest, ite_eq_left h, h] using (same i).symm
    · refine ⟨f i, (Finset.mem_insert.mp (incident i)).resolve_left h, ?_⟩
      simpa only [dest, ite_eq_right h] using same i



def east (c : Fin 36) : Fin 36 := ⟨(c.val+1) % 36, by omega⟩

private def west (c : Fin 36) : Fin 36 := ⟨(c.val+35) % 36, by omega⟩

private lemma layerCost {a v b W area : ℕ} (h : a ≤ 2*v+b) (hv : v ≤ W)
    (hzero : b = 0 → v < 18 → a = 0) (hW : W ≤ 6) (harea : area ≤ W^2) :
    area + a ≤ (W+b)^2 := by
  by_cases hb : b = 0
  · have := hzero hb (by omega)
    subst b
    simp_all
  · have hb1 : 1 ≤ b := by omega
    have hmul := Nat.mul_le_mul_left W hb1
    have hsquare := Nat.mul_le_mul_left b hb1
    nlinarith

private lemma joinSides {a b x y : ℕ} (h : a ≤ x^2) (h' : b ≤ y^2) (hc : x+y ≤ 6) : a+b ≤ 36 := by
  have hsq := Nat.pow_le_pow_left hc 2
  nlinarith only [h, h', hsq, Nat.zero_le (x*y)]

private lemma sumK (f : Fin 16 → ℕ) : ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

set_option maxHeartbeats 4000000 in
private lemma numBound_0 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 0 = 0) (hp : p 0 = 0) (hq : q 0 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : bp 0 + (((((((((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 0]; ac_rfl) | (have e := split 0; omega)
  have pDone : 0 ≤ (bp 0)^2 := Nat.zero_le _
  have hWq : (((((((((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have hWq11 := le_trans (Nat.le_add_right _ _) hWq12
  have hWq10 := le_trans (Nat.le_add_right _ _) hWq11
  have hWq9 := le_trans (Nat.le_add_right _ _) hWq10
  have hWq8 := le_trans (Nat.le_add_right _ _) hWq9
  have hWq7 := le_trans (Nat.le_add_right _ _) hWq8
  have hWq6 := le_trans (Nat.le_add_right _ _) hWq7
  have hWq5 := le_trans (Nat.le_add_right _ _) hWq6
  have hWq4 := le_trans (Nat.le_add_right _ _) hWq5
  have hWq3 := le_trans (Nat.le_add_right _ _) hWq4
  have hWq2 := le_trans (Nat.le_add_right _ _) hWq3
  have hWq1 := le_trans (Nat.le_add_right _ _) hWq2
  have qV1 : q 1 ≤ bq 0 := (qvert 0 1 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA1 := layerCost (aqer 1) qV1 (qzero 1) hWq1 (show 0 ≤ (bq 0)^2 from Nat.zero_le _)
  have qV2 := (qvert 1 2 (by decide)).trans (Nat.add_le_add qV1 (Nat.le.intro ((Nat.add_comm _ _).trans (split 1))))
  have qA2 := layerCost (aqer 2) qV2 (qzero 2) hWq2 qA1
  have qV3 := (qvert 2 3 (by decide)).trans (Nat.add_le_add qV2 (Nat.le.intro ((Nat.add_comm _ _).trans (split 2))))
  have qA3 := layerCost (aqer 3) qV3 (qzero 3) hWq3 qA2
  have qV4 := (qvert 3 4 (by decide)).trans (Nat.add_le_add qV3 (Nat.le.intro ((Nat.add_comm _ _).trans (split 3))))
  have qA4 := layerCost (aqer 4) qV4 (qzero 4) hWq4 qA3
  have qV5 := (qvert 4 5 (by decide)).trans (Nat.add_le_add qV4 (Nat.le.intro ((Nat.add_comm _ _).trans (split 4))))
  have qA5 := layerCost (aqer 5) qV5 (qzero 5) hWq5 qA4
  have qV6 := (qvert 5 6 (by decide)).trans (Nat.add_le_add qV5 (Nat.le.intro ((Nat.add_comm _ _).trans (split 5))))
  have qA6 := layerCost (aqer 6) qV6 (qzero 6) hWq6 qA5
  have qV7 := (qvert 6 7 (by decide)).trans (Nat.add_le_add qV6 (Nat.le.intro ((Nat.add_comm _ _).trans (split 6))))
  have qA7 := layerCost (aqer 7) qV7 (qzero 7) hWq7 qA6
  have qV8 := (qvert 7 8 (by decide)).trans (Nat.add_le_add qV7 (Nat.le.intro ((Nat.add_comm _ _).trans (split 7))))
  have qA8 := layerCost (aqer 8) qV8 (qzero 8) hWq8 qA7
  have qV9 := (qvert 8 9 (by decide)).trans (Nat.add_le_add qV8 (Nat.le.intro ((Nat.add_comm _ _).trans (split 8))))
  have qA9 := layerCost (aqer 9) qV9 (qzero 9) hWq9 qA8
  have qV10 := (qvert 9 10 (by decide)).trans (Nat.add_le_add qV9 (Nat.le.intro ((Nat.add_comm _ _).trans (split 9))))
  have qA10 := layerCost (aqer 10) qV10 (qzero 10) hWq10 qA9
  have qV11 := (qvert 10 11 (by decide)).trans (Nat.add_le_add qV10 (Nat.le.intro ((Nat.add_comm _ _).trans (split 10))))
  have qA11 := layerCost (aqer 11) qV11 (qzero 11) hWq11 qA10
  have qV12 := (qvert 11 12 (by decide)).trans (Nat.add_le_add qV11 (Nat.le.intro ((Nat.add_comm _ _).trans (split 11))))
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 qA11
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : (((((((((((((((0+a 1)+a 2)+a 3)+a 4)+a 5)+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12)+a 13)+a 14)+a 15) ≤ ((((((((((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_1 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 1 = 0) (hp : p 1 = 0) (hq : q 1 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : (bp 1+b 0) + ((((((((((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 1]; ac_rfl) | (have e := split 1; omega)
  have hWp : (bp 1+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have pV0 : p 0 ≤ bp 1 := (pvert 0 1 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 (show 0 ≤ (bp 1)^2 from Nat.zero_le _)
  have pDone : (0+a 0) ≤ ((bp 1+b 0))^2 := pA0
  have hWq : ((((((((((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have hWq11 := le_trans (Nat.le_add_right _ _) hWq12
  have hWq10 := le_trans (Nat.le_add_right _ _) hWq11
  have hWq9 := le_trans (Nat.le_add_right _ _) hWq10
  have hWq8 := le_trans (Nat.le_add_right _ _) hWq9
  have hWq7 := le_trans (Nat.le_add_right _ _) hWq8
  have hWq6 := le_trans (Nat.le_add_right _ _) hWq7
  have hWq5 := le_trans (Nat.le_add_right _ _) hWq6
  have hWq4 := le_trans (Nat.le_add_right _ _) hWq5
  have hWq3 := le_trans (Nat.le_add_right _ _) hWq4
  have hWq2 := le_trans (Nat.le_add_right _ _) hWq3
  have qV2 : q 2 ≤ bq 1 := (qvert 1 2 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA2 := layerCost (aqer 2) qV2 (qzero 2) hWq2 (show 0 ≤ (bq 1)^2 from Nat.zero_le _)
  have qV3 := (qvert 2 3 (by decide)).trans (Nat.add_le_add qV2 (Nat.le.intro ((Nat.add_comm _ _).trans (split 2))))
  have qA3 := layerCost (aqer 3) qV3 (qzero 3) hWq3 qA2
  have qV4 := (qvert 3 4 (by decide)).trans (Nat.add_le_add qV3 (Nat.le.intro ((Nat.add_comm _ _).trans (split 3))))
  have qA4 := layerCost (aqer 4) qV4 (qzero 4) hWq4 qA3
  have qV5 := (qvert 4 5 (by decide)).trans (Nat.add_le_add qV4 (Nat.le.intro ((Nat.add_comm _ _).trans (split 4))))
  have qA5 := layerCost (aqer 5) qV5 (qzero 5) hWq5 qA4
  have qV6 := (qvert 5 6 (by decide)).trans (Nat.add_le_add qV5 (Nat.le.intro ((Nat.add_comm _ _).trans (split 5))))
  have qA6 := layerCost (aqer 6) qV6 (qzero 6) hWq6 qA5
  have qV7 := (qvert 6 7 (by decide)).trans (Nat.add_le_add qV6 (Nat.le.intro ((Nat.add_comm _ _).trans (split 6))))
  have qA7 := layerCost (aqer 7) qV7 (qzero 7) hWq7 qA6
  have qV8 := (qvert 7 8 (by decide)).trans (Nat.add_le_add qV7 (Nat.le.intro ((Nat.add_comm _ _).trans (split 7))))
  have qA8 := layerCost (aqer 8) qV8 (qzero 8) hWq8 qA7
  have qV9 := (qvert 8 9 (by decide)).trans (Nat.add_le_add qV8 (Nat.le.intro ((Nat.add_comm _ _).trans (split 8))))
  have qA9 := layerCost (aqer 9) qV9 (qzero 9) hWq9 qA8
  have qV10 := (qvert 9 10 (by decide)).trans (Nat.add_le_add qV9 (Nat.le.intro ((Nat.add_comm _ _).trans (split 9))))
  have qA10 := layerCost (aqer 10) qV10 (qzero 10) hWq10 qA9
  have qV11 := (qvert 10 11 (by decide)).trans (Nat.add_le_add qV10 (Nat.le.intro ((Nat.add_comm _ _).trans (split 10))))
  have qA11 := layerCost (aqer 11) qV11 (qzero 11) hWq11 qA10
  have qV12 := (qvert 11 12 (by decide)).trans (Nat.add_le_add qV11 (Nat.le.intro ((Nat.add_comm _ _).trans (split 11))))
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 qA11
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : ((((((((((((((0+a 2)+a 3)+a 4)+a 5)+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12)+a 13)+a 14)+a 15) ≤ (((((((((((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_2 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 2 = 0) (hp : p 2 = 0) (hq : q 2 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : ((bp 2+b 1)+b 0) + (((((((((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 2]; ac_rfl) | (have e := split 2; omega)
  have hWp : ((bp 2+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have pV1 : p 1 ≤ bp 2 := (pvert 1 2 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 (show 0 ≤ (bp 2)^2 from Nat.zero_le _)
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : ((0+a 1)+a 0) ≤ (((bp 2+b 1)+b 0))^2 := pA0
  have hWq : (((((((((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have hWq11 := le_trans (Nat.le_add_right _ _) hWq12
  have hWq10 := le_trans (Nat.le_add_right _ _) hWq11
  have hWq9 := le_trans (Nat.le_add_right _ _) hWq10
  have hWq8 := le_trans (Nat.le_add_right _ _) hWq9
  have hWq7 := le_trans (Nat.le_add_right _ _) hWq8
  have hWq6 := le_trans (Nat.le_add_right _ _) hWq7
  have hWq5 := le_trans (Nat.le_add_right _ _) hWq6
  have hWq4 := le_trans (Nat.le_add_right _ _) hWq5
  have hWq3 := le_trans (Nat.le_add_right _ _) hWq4
  have qV3 : q 3 ≤ bq 2 := (qvert 2 3 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA3 := layerCost (aqer 3) qV3 (qzero 3) hWq3 (show 0 ≤ (bq 2)^2 from Nat.zero_le _)
  have qV4 := (qvert 3 4 (by decide)).trans (Nat.add_le_add qV3 (Nat.le.intro ((Nat.add_comm _ _).trans (split 3))))
  have qA4 := layerCost (aqer 4) qV4 (qzero 4) hWq4 qA3
  have qV5 := (qvert 4 5 (by decide)).trans (Nat.add_le_add qV4 (Nat.le.intro ((Nat.add_comm _ _).trans (split 4))))
  have qA5 := layerCost (aqer 5) qV5 (qzero 5) hWq5 qA4
  have qV6 := (qvert 5 6 (by decide)).trans (Nat.add_le_add qV5 (Nat.le.intro ((Nat.add_comm _ _).trans (split 5))))
  have qA6 := layerCost (aqer 6) qV6 (qzero 6) hWq6 qA5
  have qV7 := (qvert 6 7 (by decide)).trans (Nat.add_le_add qV6 (Nat.le.intro ((Nat.add_comm _ _).trans (split 6))))
  have qA7 := layerCost (aqer 7) qV7 (qzero 7) hWq7 qA6
  have qV8 := (qvert 7 8 (by decide)).trans (Nat.add_le_add qV7 (Nat.le.intro ((Nat.add_comm _ _).trans (split 7))))
  have qA8 := layerCost (aqer 8) qV8 (qzero 8) hWq8 qA7
  have qV9 := (qvert 8 9 (by decide)).trans (Nat.add_le_add qV8 (Nat.le.intro ((Nat.add_comm _ _).trans (split 8))))
  have qA9 := layerCost (aqer 9) qV9 (qzero 9) hWq9 qA8
  have qV10 := (qvert 9 10 (by decide)).trans (Nat.add_le_add qV9 (Nat.le.intro ((Nat.add_comm _ _).trans (split 9))))
  have qA10 := layerCost (aqer 10) qV10 (qzero 10) hWq10 qA9
  have qV11 := (qvert 10 11 (by decide)).trans (Nat.add_le_add qV10 (Nat.le.intro ((Nat.add_comm _ _).trans (split 10))))
  have qA11 := layerCost (aqer 11) qV11 (qzero 11) hWq11 qA10
  have qV12 := (qvert 11 12 (by decide)).trans (Nat.add_le_add qV11 (Nat.le.intro ((Nat.add_comm _ _).trans (split 11))))
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 qA11
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : (((((((((((((0+a 3)+a 4)+a 5)+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12)+a 13)+a 14)+a 15) ≤ ((((((((((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_3 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 3 = 0) (hp : p 3 = 0) (hq : q 3 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : (((bp 3+b 2)+b 1)+b 0) + ((((((((((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 3]; ac_rfl) | (have e := split 3; omega)
  have hWp : (((bp 3+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have pV2 : p 2 ≤ bp 3 := (pvert 2 3 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 (show 0 ≤ (bp 3)^2 from Nat.zero_le _)
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : (((0+a 2)+a 1)+a 0) ≤ ((((bp 3+b 2)+b 1)+b 0))^2 := pA0
  have hWq : ((((((((((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have hWq11 := le_trans (Nat.le_add_right _ _) hWq12
  have hWq10 := le_trans (Nat.le_add_right _ _) hWq11
  have hWq9 := le_trans (Nat.le_add_right _ _) hWq10
  have hWq8 := le_trans (Nat.le_add_right _ _) hWq9
  have hWq7 := le_trans (Nat.le_add_right _ _) hWq8
  have hWq6 := le_trans (Nat.le_add_right _ _) hWq7
  have hWq5 := le_trans (Nat.le_add_right _ _) hWq6
  have hWq4 := le_trans (Nat.le_add_right _ _) hWq5
  have qV4 : q 4 ≤ bq 3 := (qvert 3 4 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA4 := layerCost (aqer 4) qV4 (qzero 4) hWq4 (show 0 ≤ (bq 3)^2 from Nat.zero_le _)
  have qV5 := (qvert 4 5 (by decide)).trans (Nat.add_le_add qV4 (Nat.le.intro ((Nat.add_comm _ _).trans (split 4))))
  have qA5 := layerCost (aqer 5) qV5 (qzero 5) hWq5 qA4
  have qV6 := (qvert 5 6 (by decide)).trans (Nat.add_le_add qV5 (Nat.le.intro ((Nat.add_comm _ _).trans (split 5))))
  have qA6 := layerCost (aqer 6) qV6 (qzero 6) hWq6 qA5
  have qV7 := (qvert 6 7 (by decide)).trans (Nat.add_le_add qV6 (Nat.le.intro ((Nat.add_comm _ _).trans (split 6))))
  have qA7 := layerCost (aqer 7) qV7 (qzero 7) hWq7 qA6
  have qV8 := (qvert 7 8 (by decide)).trans (Nat.add_le_add qV7 (Nat.le.intro ((Nat.add_comm _ _).trans (split 7))))
  have qA8 := layerCost (aqer 8) qV8 (qzero 8) hWq8 qA7
  have qV9 := (qvert 8 9 (by decide)).trans (Nat.add_le_add qV8 (Nat.le.intro ((Nat.add_comm _ _).trans (split 8))))
  have qA9 := layerCost (aqer 9) qV9 (qzero 9) hWq9 qA8
  have qV10 := (qvert 9 10 (by decide)).trans (Nat.add_le_add qV9 (Nat.le.intro ((Nat.add_comm _ _).trans (split 9))))
  have qA10 := layerCost (aqer 10) qV10 (qzero 10) hWq10 qA9
  have qV11 := (qvert 10 11 (by decide)).trans (Nat.add_le_add qV10 (Nat.le.intro ((Nat.add_comm _ _).trans (split 10))))
  have qA11 := layerCost (aqer 11) qV11 (qzero 11) hWq11 qA10
  have qV12 := (qvert 11 12 (by decide)).trans (Nat.add_le_add qV11 (Nat.le.intro ((Nat.add_comm _ _).trans (split 11))))
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 qA11
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : ((((((((((((0+a 4)+a 5)+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12)+a 13)+a 14)+a 15) ≤ (((((((((((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_4 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 4 = 0) (hp : p 4 = 0) (hq : q 4 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : ((((bp 4+b 3)+b 2)+b 1)+b 0) + (((((((((((bq 4+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 4]; ac_rfl) | (have e := split 4; omega)
  have hWp : ((((bp 4+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have pV3 : p 3 ≤ bp 4 := (pvert 3 4 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 (show 0 ≤ (bp 4)^2 from Nat.zero_le _)
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : ((((0+a 3)+a 2)+a 1)+a 0) ≤ (((((bp 4+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have hWq : (((((((((((bq 4+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have hWq11 := le_trans (Nat.le_add_right _ _) hWq12
  have hWq10 := le_trans (Nat.le_add_right _ _) hWq11
  have hWq9 := le_trans (Nat.le_add_right _ _) hWq10
  have hWq8 := le_trans (Nat.le_add_right _ _) hWq9
  have hWq7 := le_trans (Nat.le_add_right _ _) hWq8
  have hWq6 := le_trans (Nat.le_add_right _ _) hWq7
  have hWq5 := le_trans (Nat.le_add_right _ _) hWq6
  have qV5 : q 5 ≤ bq 4 := (qvert 4 5 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA5 := layerCost (aqer 5) qV5 (qzero 5) hWq5 (show 0 ≤ (bq 4)^2 from Nat.zero_le _)
  have qV6 := (qvert 5 6 (by decide)).trans (Nat.add_le_add qV5 (Nat.le.intro ((Nat.add_comm _ _).trans (split 5))))
  have qA6 := layerCost (aqer 6) qV6 (qzero 6) hWq6 qA5
  have qV7 := (qvert 6 7 (by decide)).trans (Nat.add_le_add qV6 (Nat.le.intro ((Nat.add_comm _ _).trans (split 6))))
  have qA7 := layerCost (aqer 7) qV7 (qzero 7) hWq7 qA6
  have qV8 := (qvert 7 8 (by decide)).trans (Nat.add_le_add qV7 (Nat.le.intro ((Nat.add_comm _ _).trans (split 7))))
  have qA8 := layerCost (aqer 8) qV8 (qzero 8) hWq8 qA7
  have qV9 := (qvert 8 9 (by decide)).trans (Nat.add_le_add qV8 (Nat.le.intro ((Nat.add_comm _ _).trans (split 8))))
  have qA9 := layerCost (aqer 9) qV9 (qzero 9) hWq9 qA8
  have qV10 := (qvert 9 10 (by decide)).trans (Nat.add_le_add qV9 (Nat.le.intro ((Nat.add_comm _ _).trans (split 9))))
  have qA10 := layerCost (aqer 10) qV10 (qzero 10) hWq10 qA9
  have qV11 := (qvert 10 11 (by decide)).trans (Nat.add_le_add qV10 (Nat.le.intro ((Nat.add_comm _ _).trans (split 10))))
  have qA11 := layerCost (aqer 11) qV11 (qzero 11) hWq11 qA10
  have qV12 := (qvert 11 12 (by decide)).trans (Nat.add_le_add qV11 (Nat.le.intro ((Nat.add_comm _ _).trans (split 11))))
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 qA11
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : (((((((((((0+a 5)+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12)+a 13)+a 14)+a 15) ≤ ((((((((((((bq 4+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_5 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 5 = 0) (hp : p 5 = 0) (hq : q 5 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : (((((bp 5+b 4)+b 3)+b 2)+b 1)+b 0) + ((((((((((bq 5+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 5]; ac_rfl) | (have e := split 5; omega)
  have hWp : (((((bp 5+b 4)+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have hWp4 := le_trans (Nat.le_add_right _ _) hWp3
  have pV4 : p 4 ≤ bp 5 := (pvert 4 5 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA4 := layerCost (aper 4) pV4 (pzero 4) hWp4 (show 0 ≤ (bp 5)^2 from Nat.zero_le _)
  have pV3 := (pvert 3 4 (by decide)).trans (Nat.add_le_add pV4 (Nat.le.intro (split 4)))
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 pA4
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : (((((0+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((bp 5+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have hWq : ((((((((((bq 5+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have hWq11 := le_trans (Nat.le_add_right _ _) hWq12
  have hWq10 := le_trans (Nat.le_add_right _ _) hWq11
  have hWq9 := le_trans (Nat.le_add_right _ _) hWq10
  have hWq8 := le_trans (Nat.le_add_right _ _) hWq9
  have hWq7 := le_trans (Nat.le_add_right _ _) hWq8
  have hWq6 := le_trans (Nat.le_add_right _ _) hWq7
  have qV6 : q 6 ≤ bq 5 := (qvert 5 6 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA6 := layerCost (aqer 6) qV6 (qzero 6) hWq6 (show 0 ≤ (bq 5)^2 from Nat.zero_le _)
  have qV7 := (qvert 6 7 (by decide)).trans (Nat.add_le_add qV6 (Nat.le.intro ((Nat.add_comm _ _).trans (split 6))))
  have qA7 := layerCost (aqer 7) qV7 (qzero 7) hWq7 qA6
  have qV8 := (qvert 7 8 (by decide)).trans (Nat.add_le_add qV7 (Nat.le.intro ((Nat.add_comm _ _).trans (split 7))))
  have qA8 := layerCost (aqer 8) qV8 (qzero 8) hWq8 qA7
  have qV9 := (qvert 8 9 (by decide)).trans (Nat.add_le_add qV8 (Nat.le.intro ((Nat.add_comm _ _).trans (split 8))))
  have qA9 := layerCost (aqer 9) qV9 (qzero 9) hWq9 qA8
  have qV10 := (qvert 9 10 (by decide)).trans (Nat.add_le_add qV9 (Nat.le.intro ((Nat.add_comm _ _).trans (split 9))))
  have qA10 := layerCost (aqer 10) qV10 (qzero 10) hWq10 qA9
  have qV11 := (qvert 10 11 (by decide)).trans (Nat.add_le_add qV10 (Nat.le.intro ((Nat.add_comm _ _).trans (split 10))))
  have qA11 := layerCost (aqer 11) qV11 (qzero 11) hWq11 qA10
  have qV12 := (qvert 11 12 (by decide)).trans (Nat.add_le_add qV11 (Nat.le.intro ((Nat.add_comm _ _).trans (split 11))))
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 qA11
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : ((((((((((0+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12)+a 13)+a 14)+a 15) ≤ (((((((((((bq 5+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_6 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 6 = 0) (hp : p 6 = 0) (hq : q 6 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : ((((((bp 6+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + (((((((((bq 6+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 6]; ac_rfl) | (have e := split 6; omega)
  have hWp : ((((((bp 6+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have hWp4 := le_trans (Nat.le_add_right _ _) hWp3
  have hWp5 := le_trans (Nat.le_add_right _ _) hWp4
  have pV5 : p 5 ≤ bp 6 := (pvert 5 6 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA5 := layerCost (aper 5) pV5 (pzero 5) hWp5 (show 0 ≤ (bp 6)^2 from Nat.zero_le _)
  have pV4 := (pvert 4 5 (by decide)).trans (Nat.add_le_add pV5 (Nat.le.intro (split 5)))
  have pA4 := layerCost (aper 4) pV4 (pzero 4) hWp4 pA5
  have pV3 := (pvert 3 4 (by decide)).trans (Nat.add_le_add pV4 (Nat.le.intro (split 4)))
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 pA4
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : ((((((0+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ (((((((bp 6+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have hWq : (((((((((bq 6+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have hWq11 := le_trans (Nat.le_add_right _ _) hWq12
  have hWq10 := le_trans (Nat.le_add_right _ _) hWq11
  have hWq9 := le_trans (Nat.le_add_right _ _) hWq10
  have hWq8 := le_trans (Nat.le_add_right _ _) hWq9
  have hWq7 := le_trans (Nat.le_add_right _ _) hWq8
  have qV7 : q 7 ≤ bq 6 := (qvert 6 7 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA7 := layerCost (aqer 7) qV7 (qzero 7) hWq7 (show 0 ≤ (bq 6)^2 from Nat.zero_le _)
  have qV8 := (qvert 7 8 (by decide)).trans (Nat.add_le_add qV7 (Nat.le.intro ((Nat.add_comm _ _).trans (split 7))))
  have qA8 := layerCost (aqer 8) qV8 (qzero 8) hWq8 qA7
  have qV9 := (qvert 8 9 (by decide)).trans (Nat.add_le_add qV8 (Nat.le.intro ((Nat.add_comm _ _).trans (split 8))))
  have qA9 := layerCost (aqer 9) qV9 (qzero 9) hWq9 qA8
  have qV10 := (qvert 9 10 (by decide)).trans (Nat.add_le_add qV9 (Nat.le.intro ((Nat.add_comm _ _).trans (split 9))))
  have qA10 := layerCost (aqer 10) qV10 (qzero 10) hWq10 qA9
  have qV11 := (qvert 10 11 (by decide)).trans (Nat.add_le_add qV10 (Nat.le.intro ((Nat.add_comm _ _).trans (split 10))))
  have qA11 := layerCost (aqer 11) qV11 (qzero 11) hWq11 qA10
  have qV12 := (qvert 11 12 (by decide)).trans (Nat.add_le_add qV11 (Nat.le.intro ((Nat.add_comm _ _).trans (split 11))))
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 qA11
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : (((((((((0+a 7)+a 8)+a 9)+a 10)+a 11)+a 12)+a 13)+a 14)+a 15) ≤ ((((((((((bq 6+b 7)+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_7 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 7 = 0) (hp : p 7 = 0) (hq : q 7 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : (((((((bp 7+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + ((((((((bq 7+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 7]; ac_rfl) | (have e := split 7; omega)
  have hWp : (((((((bp 7+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have hWp4 := le_trans (Nat.le_add_right _ _) hWp3
  have hWp5 := le_trans (Nat.le_add_right _ _) hWp4
  have hWp6 := le_trans (Nat.le_add_right _ _) hWp5
  have pV6 : p 6 ≤ bp 7 := (pvert 6 7 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA6 := layerCost (aper 6) pV6 (pzero 6) hWp6 (show 0 ≤ (bp 7)^2 from Nat.zero_le _)
  have pV5 := (pvert 5 6 (by decide)).trans (Nat.add_le_add pV6 (Nat.le.intro (split 6)))
  have pA5 := layerCost (aper 5) pV5 (pzero 5) hWp5 pA6
  have pV4 := (pvert 4 5 (by decide)).trans (Nat.add_le_add pV5 (Nat.le.intro (split 5)))
  have pA4 := layerCost (aper 4) pV4 (pzero 4) hWp4 pA5
  have pV3 := (pvert 3 4 (by decide)).trans (Nat.add_le_add pV4 (Nat.le.intro (split 4)))
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 pA4
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : (((((((0+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((((bp 7+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have hWq : ((((((((bq 7+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have hWq11 := le_trans (Nat.le_add_right _ _) hWq12
  have hWq10 := le_trans (Nat.le_add_right _ _) hWq11
  have hWq9 := le_trans (Nat.le_add_right _ _) hWq10
  have hWq8 := le_trans (Nat.le_add_right _ _) hWq9
  have qV8 : q 8 ≤ bq 7 := (qvert 7 8 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA8 := layerCost (aqer 8) qV8 (qzero 8) hWq8 (show 0 ≤ (bq 7)^2 from Nat.zero_le _)
  have qV9 := (qvert 8 9 (by decide)).trans (Nat.add_le_add qV8 (Nat.le.intro ((Nat.add_comm _ _).trans (split 8))))
  have qA9 := layerCost (aqer 9) qV9 (qzero 9) hWq9 qA8
  have qV10 := (qvert 9 10 (by decide)).trans (Nat.add_le_add qV9 (Nat.le.intro ((Nat.add_comm _ _).trans (split 9))))
  have qA10 := layerCost (aqer 10) qV10 (qzero 10) hWq10 qA9
  have qV11 := (qvert 10 11 (by decide)).trans (Nat.add_le_add qV10 (Nat.le.intro ((Nat.add_comm _ _).trans (split 10))))
  have qA11 := layerCost (aqer 11) qV11 (qzero 11) hWq11 qA10
  have qV12 := (qvert 11 12 (by decide)).trans (Nat.add_le_add qV11 (Nat.le.intro ((Nat.add_comm _ _).trans (split 11))))
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 qA11
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : ((((((((0+a 8)+a 9)+a 10)+a 11)+a 12)+a 13)+a 14)+a 15) ≤ (((((((((bq 7+b 8)+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_8 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 8 = 0) (hp : p 8 = 0) (hq : q 8 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : ((((((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + (((((((bq 8+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 8]; ac_rfl) | (have e := split 8; omega)
  have hWp : ((((((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have hWp4 := le_trans (Nat.le_add_right _ _) hWp3
  have hWp5 := le_trans (Nat.le_add_right _ _) hWp4
  have hWp6 := le_trans (Nat.le_add_right _ _) hWp5
  have hWp7 := le_trans (Nat.le_add_right _ _) hWp6
  have pV7 : p 7 ≤ bp 8 := (pvert 7 8 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA7 := layerCost (aper 7) pV7 (pzero 7) hWp7 (show 0 ≤ (bp 8)^2 from Nat.zero_le _)
  have pV6 := (pvert 6 7 (by decide)).trans (Nat.add_le_add pV7 (Nat.le.intro (split 7)))
  have pA6 := layerCost (aper 6) pV6 (pzero 6) hWp6 pA7
  have pV5 := (pvert 5 6 (by decide)).trans (Nat.add_le_add pV6 (Nat.le.intro (split 6)))
  have pA5 := layerCost (aper 5) pV5 (pzero 5) hWp5 pA6
  have pV4 := (pvert 4 5 (by decide)).trans (Nat.add_le_add pV5 (Nat.le.intro (split 5)))
  have pA4 := layerCost (aper 4) pV4 (pzero 4) hWp4 pA5
  have pV3 := (pvert 3 4 (by decide)).trans (Nat.add_le_add pV4 (Nat.le.intro (split 4)))
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 pA4
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : ((((((((0+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ (((((((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have hWq : (((((((bq 8+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have hWq11 := le_trans (Nat.le_add_right _ _) hWq12
  have hWq10 := le_trans (Nat.le_add_right _ _) hWq11
  have hWq9 := le_trans (Nat.le_add_right _ _) hWq10
  have qV9 : q 9 ≤ bq 8 := (qvert 8 9 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA9 := layerCost (aqer 9) qV9 (qzero 9) hWq9 (show 0 ≤ (bq 8)^2 from Nat.zero_le _)
  have qV10 := (qvert 9 10 (by decide)).trans (Nat.add_le_add qV9 (Nat.le.intro ((Nat.add_comm _ _).trans (split 9))))
  have qA10 := layerCost (aqer 10) qV10 (qzero 10) hWq10 qA9
  have qV11 := (qvert 10 11 (by decide)).trans (Nat.add_le_add qV10 (Nat.le.intro ((Nat.add_comm _ _).trans (split 10))))
  have qA11 := layerCost (aqer 11) qV11 (qzero 11) hWq11 qA10
  have qV12 := (qvert 11 12 (by decide)).trans (Nat.add_le_add qV11 (Nat.le.intro ((Nat.add_comm _ _).trans (split 11))))
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 qA11
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : (((((((0+a 9)+a 10)+a 11)+a 12)+a 13)+a 14)+a 15) ≤ ((((((((bq 8+b 9)+b 10)+b 11)+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_9 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 9 = 0) (hp : p 9 = 0) (hq : q 9 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : (((((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + ((((((bq 9+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 9]; ac_rfl) | (have e := split 9; omega)
  have hWp : (((((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have hWp4 := le_trans (Nat.le_add_right _ _) hWp3
  have hWp5 := le_trans (Nat.le_add_right _ _) hWp4
  have hWp6 := le_trans (Nat.le_add_right _ _) hWp5
  have hWp7 := le_trans (Nat.le_add_right _ _) hWp6
  have hWp8 := le_trans (Nat.le_add_right _ _) hWp7
  have pV8 : p 8 ≤ bp 9 := (pvert 8 9 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA8 := layerCost (aper 8) pV8 (pzero 8) hWp8 (show 0 ≤ (bp 9)^2 from Nat.zero_le _)
  have pV7 := (pvert 7 8 (by decide)).trans (Nat.add_le_add pV8 (Nat.le.intro (split 8)))
  have pA7 := layerCost (aper 7) pV7 (pzero 7) hWp7 pA8
  have pV6 := (pvert 6 7 (by decide)).trans (Nat.add_le_add pV7 (Nat.le.intro (split 7)))
  have pA6 := layerCost (aper 6) pV6 (pzero 6) hWp6 pA7
  have pV5 := (pvert 5 6 (by decide)).trans (Nat.add_le_add pV6 (Nat.le.intro (split 6)))
  have pA5 := layerCost (aper 5) pV5 (pzero 5) hWp5 pA6
  have pV4 := (pvert 4 5 (by decide)).trans (Nat.add_le_add pV5 (Nat.le.intro (split 5)))
  have pA4 := layerCost (aper 4) pV4 (pzero 4) hWp4 pA5
  have pV3 := (pvert 3 4 (by decide)).trans (Nat.add_le_add pV4 (Nat.le.intro (split 4)))
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 pA4
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : (((((((((0+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have hWq : ((((((bq 9+b 10)+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have hWq11 := le_trans (Nat.le_add_right _ _) hWq12
  have hWq10 := le_trans (Nat.le_add_right _ _) hWq11
  have qV10 : q 10 ≤ bq 9 := (qvert 9 10 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA10 := layerCost (aqer 10) qV10 (qzero 10) hWq10 (show 0 ≤ (bq 9)^2 from Nat.zero_le _)
  have qV11 := (qvert 10 11 (by decide)).trans (Nat.add_le_add qV10 (Nat.le.intro ((Nat.add_comm _ _).trans (split 10))))
  have qA11 := layerCost (aqer 11) qV11 (qzero 11) hWq11 qA10
  have qV12 := (qvert 11 12 (by decide)).trans (Nat.add_le_add qV11 (Nat.le.intro ((Nat.add_comm _ _).trans (split 11))))
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 qA11
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : ((((((0+a 10)+a 11)+a 12)+a 13)+a 14)+a 15) ≤ (((((((bq 9+b 10)+b 11)+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_10 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 10 = 0) (hp : p 10 = 0) (hq : q 10 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : ((((((((((bp 10+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + (((((bq 10+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 10]; ac_rfl) | (have e := split 10; omega)
  have hWp : ((((((((((bp 10+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have hWp4 := le_trans (Nat.le_add_right _ _) hWp3
  have hWp5 := le_trans (Nat.le_add_right _ _) hWp4
  have hWp6 := le_trans (Nat.le_add_right _ _) hWp5
  have hWp7 := le_trans (Nat.le_add_right _ _) hWp6
  have hWp8 := le_trans (Nat.le_add_right _ _) hWp7
  have hWp9 := le_trans (Nat.le_add_right _ _) hWp8
  have pV9 : p 9 ≤ bp 10 := (pvert 9 10 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA9 := layerCost (aper 9) pV9 (pzero 9) hWp9 (show 0 ≤ (bp 10)^2 from Nat.zero_le _)
  have pV8 := (pvert 8 9 (by decide)).trans (Nat.add_le_add pV9 (Nat.le.intro (split 9)))
  have pA8 := layerCost (aper 8) pV8 (pzero 8) hWp8 pA9
  have pV7 := (pvert 7 8 (by decide)).trans (Nat.add_le_add pV8 (Nat.le.intro (split 8)))
  have pA7 := layerCost (aper 7) pV7 (pzero 7) hWp7 pA8
  have pV6 := (pvert 6 7 (by decide)).trans (Nat.add_le_add pV7 (Nat.le.intro (split 7)))
  have pA6 := layerCost (aper 6) pV6 (pzero 6) hWp6 pA7
  have pV5 := (pvert 5 6 (by decide)).trans (Nat.add_le_add pV6 (Nat.le.intro (split 6)))
  have pA5 := layerCost (aper 5) pV5 (pzero 5) hWp5 pA6
  have pV4 := (pvert 4 5 (by decide)).trans (Nat.add_le_add pV5 (Nat.le.intro (split 5)))
  have pA4 := layerCost (aper 4) pV4 (pzero 4) hWp4 pA5
  have pV3 := (pvert 3 4 (by decide)).trans (Nat.add_le_add pV4 (Nat.le.intro (split 4)))
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 pA4
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : ((((((((((0+a 9)+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ (((((((((((bp 10+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have hWq : (((((bq 10+b 11)+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have hWq11 := le_trans (Nat.le_add_right _ _) hWq12
  have qV11 : q 11 ≤ bq 10 := (qvert 10 11 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA11 := layerCost (aqer 11) qV11 (qzero 11) hWq11 (show 0 ≤ (bq 10)^2 from Nat.zero_le _)
  have qV12 := (qvert 11 12 (by decide)).trans (Nat.add_le_add qV11 (Nat.le.intro ((Nat.add_comm _ _).trans (split 11))))
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 qA11
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : (((((0+a 11)+a 12)+a 13)+a 14)+a 15) ≤ ((((((bq 10+b 11)+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_11 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 11 = 0) (hp : p 11 = 0) (hq : q 11 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : (((((((((((bp 11+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + ((((bq 11+b 12)+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 11]; ac_rfl) | (have e := split 11; omega)
  have hWp : (((((((((((bp 11+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have hWp4 := le_trans (Nat.le_add_right _ _) hWp3
  have hWp5 := le_trans (Nat.le_add_right _ _) hWp4
  have hWp6 := le_trans (Nat.le_add_right _ _) hWp5
  have hWp7 := le_trans (Nat.le_add_right _ _) hWp6
  have hWp8 := le_trans (Nat.le_add_right _ _) hWp7
  have hWp9 := le_trans (Nat.le_add_right _ _) hWp8
  have hWp10 := le_trans (Nat.le_add_right _ _) hWp9
  have pV10 : p 10 ≤ bp 11 := (pvert 10 11 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA10 := layerCost (aper 10) pV10 (pzero 10) hWp10 (show 0 ≤ (bp 11)^2 from Nat.zero_le _)
  have pV9 := (pvert 9 10 (by decide)).trans (Nat.add_le_add pV10 (Nat.le.intro (split 10)))
  have pA9 := layerCost (aper 9) pV9 (pzero 9) hWp9 pA10
  have pV8 := (pvert 8 9 (by decide)).trans (Nat.add_le_add pV9 (Nat.le.intro (split 9)))
  have pA8 := layerCost (aper 8) pV8 (pzero 8) hWp8 pA9
  have pV7 := (pvert 7 8 (by decide)).trans (Nat.add_le_add pV8 (Nat.le.intro (split 8)))
  have pA7 := layerCost (aper 7) pV7 (pzero 7) hWp7 pA8
  have pV6 := (pvert 6 7 (by decide)).trans (Nat.add_le_add pV7 (Nat.le.intro (split 7)))
  have pA6 := layerCost (aper 6) pV6 (pzero 6) hWp6 pA7
  have pV5 := (pvert 5 6 (by decide)).trans (Nat.add_le_add pV6 (Nat.le.intro (split 6)))
  have pA5 := layerCost (aper 5) pV5 (pzero 5) hWp5 pA6
  have pV4 := (pvert 4 5 (by decide)).trans (Nat.add_le_add pV5 (Nat.le.intro (split 5)))
  have pA4 := layerCost (aper 4) pV4 (pzero 4) hWp4 pA5
  have pV3 := (pvert 3 4 (by decide)).trans (Nat.add_le_add pV4 (Nat.le.intro (split 4)))
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 pA4
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : (((((((((((0+a 10)+a 9)+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((((((((bp 11+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have hWq : ((((bq 11+b 12)+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have hWq12 := le_trans (Nat.le_add_right _ _) hWq13
  have qV12 : q 12 ≤ bq 11 := (qvert 11 12 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA12 := layerCost (aqer 12) qV12 (qzero 12) hWq12 (show 0 ≤ (bq 11)^2 from Nat.zero_le _)
  have qV13 := (qvert 12 13 (by decide)).trans (Nat.add_le_add qV12 (Nat.le.intro ((Nat.add_comm _ _).trans (split 12))))
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 qA12
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : ((((0+a 12)+a 13)+a 14)+a 15) ≤ (((((bq 11+b 12)+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_12 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 12 = 0) (hp : p 12 = 0) (hq : q 12 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : ((((((((((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + (((bq 12+b 13)+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 12]; ac_rfl) | (have e := split 12; omega)
  have hWp : ((((((((((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have hWp4 := le_trans (Nat.le_add_right _ _) hWp3
  have hWp5 := le_trans (Nat.le_add_right _ _) hWp4
  have hWp6 := le_trans (Nat.le_add_right _ _) hWp5
  have hWp7 := le_trans (Nat.le_add_right _ _) hWp6
  have hWp8 := le_trans (Nat.le_add_right _ _) hWp7
  have hWp9 := le_trans (Nat.le_add_right _ _) hWp8
  have hWp10 := le_trans (Nat.le_add_right _ _) hWp9
  have hWp11 := le_trans (Nat.le_add_right _ _) hWp10
  have pV11 : p 11 ≤ bp 12 := (pvert 11 12 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA11 := layerCost (aper 11) pV11 (pzero 11) hWp11 (show 0 ≤ (bp 12)^2 from Nat.zero_le _)
  have pV10 := (pvert 10 11 (by decide)).trans (Nat.add_le_add pV11 (Nat.le.intro (split 11)))
  have pA10 := layerCost (aper 10) pV10 (pzero 10) hWp10 pA11
  have pV9 := (pvert 9 10 (by decide)).trans (Nat.add_le_add pV10 (Nat.le.intro (split 10)))
  have pA9 := layerCost (aper 9) pV9 (pzero 9) hWp9 pA10
  have pV8 := (pvert 8 9 (by decide)).trans (Nat.add_le_add pV9 (Nat.le.intro (split 9)))
  have pA8 := layerCost (aper 8) pV8 (pzero 8) hWp8 pA9
  have pV7 := (pvert 7 8 (by decide)).trans (Nat.add_le_add pV8 (Nat.le.intro (split 8)))
  have pA7 := layerCost (aper 7) pV7 (pzero 7) hWp7 pA8
  have pV6 := (pvert 6 7 (by decide)).trans (Nat.add_le_add pV7 (Nat.le.intro (split 7)))
  have pA6 := layerCost (aper 6) pV6 (pzero 6) hWp6 pA7
  have pV5 := (pvert 5 6 (by decide)).trans (Nat.add_le_add pV6 (Nat.le.intro (split 6)))
  have pA5 := layerCost (aper 5) pV5 (pzero 5) hWp5 pA6
  have pV4 := (pvert 4 5 (by decide)).trans (Nat.add_le_add pV5 (Nat.le.intro (split 5)))
  have pA4 := layerCost (aper 4) pV4 (pzero 4) hWp4 pA5
  have pV3 := (pvert 3 4 (by decide)).trans (Nat.add_le_add pV4 (Nat.le.intro (split 4)))
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 pA4
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : ((((((((((((0+a 11)+a 10)+a 9)+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ (((((((((((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have hWq : (((bq 12+b 13)+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have hWq13 := le_trans (Nat.le_add_right _ _) hWq14
  have qV13 : q 13 ≤ bq 12 := (qvert 12 13 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA13 := layerCost (aqer 13) qV13 (qzero 13) hWq13 (show 0 ≤ (bq 12)^2 from Nat.zero_le _)
  have qV14 := (qvert 13 14 (by decide)).trans (Nat.add_le_add qV13 (Nat.le.intro ((Nat.add_comm _ _).trans (split 13))))
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 qA13
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : (((0+a 13)+a 14)+a 15) ≤ ((((bq 12+b 13)+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_13 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 13 = 0) (hp : p 13 = 0) (hq : q 13 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : (((((((((((((bp 13+b 12)+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + ((bq 13+b 14)+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 13]; ac_rfl) | (have e := split 13; omega)
  have hWp : (((((((((((((bp 13+b 12)+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have hWp4 := le_trans (Nat.le_add_right _ _) hWp3
  have hWp5 := le_trans (Nat.le_add_right _ _) hWp4
  have hWp6 := le_trans (Nat.le_add_right _ _) hWp5
  have hWp7 := le_trans (Nat.le_add_right _ _) hWp6
  have hWp8 := le_trans (Nat.le_add_right _ _) hWp7
  have hWp9 := le_trans (Nat.le_add_right _ _) hWp8
  have hWp10 := le_trans (Nat.le_add_right _ _) hWp9
  have hWp11 := le_trans (Nat.le_add_right _ _) hWp10
  have hWp12 := le_trans (Nat.le_add_right _ _) hWp11
  have pV12 : p 12 ≤ bp 13 := (pvert 12 13 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA12 := layerCost (aper 12) pV12 (pzero 12) hWp12 (show 0 ≤ (bp 13)^2 from Nat.zero_le _)
  have pV11 := (pvert 11 12 (by decide)).trans (Nat.add_le_add pV12 (Nat.le.intro (split 12)))
  have pA11 := layerCost (aper 11) pV11 (pzero 11) hWp11 pA12
  have pV10 := (pvert 10 11 (by decide)).trans (Nat.add_le_add pV11 (Nat.le.intro (split 11)))
  have pA10 := layerCost (aper 10) pV10 (pzero 10) hWp10 pA11
  have pV9 := (pvert 9 10 (by decide)).trans (Nat.add_le_add pV10 (Nat.le.intro (split 10)))
  have pA9 := layerCost (aper 9) pV9 (pzero 9) hWp9 pA10
  have pV8 := (pvert 8 9 (by decide)).trans (Nat.add_le_add pV9 (Nat.le.intro (split 9)))
  have pA8 := layerCost (aper 8) pV8 (pzero 8) hWp8 pA9
  have pV7 := (pvert 7 8 (by decide)).trans (Nat.add_le_add pV8 (Nat.le.intro (split 8)))
  have pA7 := layerCost (aper 7) pV7 (pzero 7) hWp7 pA8
  have pV6 := (pvert 6 7 (by decide)).trans (Nat.add_le_add pV7 (Nat.le.intro (split 7)))
  have pA6 := layerCost (aper 6) pV6 (pzero 6) hWp6 pA7
  have pV5 := (pvert 5 6 (by decide)).trans (Nat.add_le_add pV6 (Nat.le.intro (split 6)))
  have pA5 := layerCost (aper 5) pV5 (pzero 5) hWp5 pA6
  have pV4 := (pvert 4 5 (by decide)).trans (Nat.add_le_add pV5 (Nat.le.intro (split 5)))
  have pA4 := layerCost (aper 4) pV4 (pzero 4) hWp4 pA5
  have pV3 := (pvert 3 4 (by decide)).trans (Nat.add_le_add pV4 (Nat.le.intro (split 4)))
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 pA4
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : (((((((((((((0+a 12)+a 11)+a 10)+a 9)+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((((((((((bp 13+b 12)+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have hWq : ((bq 13+b 14)+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have hWq14 := le_trans (Nat.le_add_right _ _) hWq15
  have qV14 : q 14 ≤ bq 13 := (qvert 13 14 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA14 := layerCost (aqer 14) qV14 (qzero 14) hWq14 (show 0 ≤ (bq 13)^2 from Nat.zero_le _)
  have qV15 := (qvert 14 15 (by decide)).trans (Nat.add_le_add qV14 (Nat.le.intro ((Nat.add_comm _ _).trans (split 14))))
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 qA14
  have qDone : ((0+a 14)+a 15) ≤ (((bq 13+b 14)+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_14 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 14 = 0) (hp : p 14 = 0) (hq : q 14 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : ((((((((((((((bp 14+b 13)+b 12)+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + (bq 14+b 15) ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 14]; ac_rfl) | (have e := split 14; omega)
  have hWp : ((((((((((((((bp 14+b 13)+b 12)+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have hWp4 := le_trans (Nat.le_add_right _ _) hWp3
  have hWp5 := le_trans (Nat.le_add_right _ _) hWp4
  have hWp6 := le_trans (Nat.le_add_right _ _) hWp5
  have hWp7 := le_trans (Nat.le_add_right _ _) hWp6
  have hWp8 := le_trans (Nat.le_add_right _ _) hWp7
  have hWp9 := le_trans (Nat.le_add_right _ _) hWp8
  have hWp10 := le_trans (Nat.le_add_right _ _) hWp9
  have hWp11 := le_trans (Nat.le_add_right _ _) hWp10
  have hWp12 := le_trans (Nat.le_add_right _ _) hWp11
  have hWp13 := le_trans (Nat.le_add_right _ _) hWp12
  have pV13 : p 13 ≤ bp 14 := (pvert 13 14 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA13 := layerCost (aper 13) pV13 (pzero 13) hWp13 (show 0 ≤ (bp 14)^2 from Nat.zero_le _)
  have pV12 := (pvert 12 13 (by decide)).trans (Nat.add_le_add pV13 (Nat.le.intro (split 13)))
  have pA12 := layerCost (aper 12) pV12 (pzero 12) hWp12 pA13
  have pV11 := (pvert 11 12 (by decide)).trans (Nat.add_le_add pV12 (Nat.le.intro (split 12)))
  have pA11 := layerCost (aper 11) pV11 (pzero 11) hWp11 pA12
  have pV10 := (pvert 10 11 (by decide)).trans (Nat.add_le_add pV11 (Nat.le.intro (split 11)))
  have pA10 := layerCost (aper 10) pV10 (pzero 10) hWp10 pA11
  have pV9 := (pvert 9 10 (by decide)).trans (Nat.add_le_add pV10 (Nat.le.intro (split 10)))
  have pA9 := layerCost (aper 9) pV9 (pzero 9) hWp9 pA10
  have pV8 := (pvert 8 9 (by decide)).trans (Nat.add_le_add pV9 (Nat.le.intro (split 9)))
  have pA8 := layerCost (aper 8) pV8 (pzero 8) hWp8 pA9
  have pV7 := (pvert 7 8 (by decide)).trans (Nat.add_le_add pV8 (Nat.le.intro (split 8)))
  have pA7 := layerCost (aper 7) pV7 (pzero 7) hWp7 pA8
  have pV6 := (pvert 6 7 (by decide)).trans (Nat.add_le_add pV7 (Nat.le.intro (split 7)))
  have pA6 := layerCost (aper 6) pV6 (pzero 6) hWp6 pA7
  have pV5 := (pvert 5 6 (by decide)).trans (Nat.add_le_add pV6 (Nat.le.intro (split 6)))
  have pA5 := layerCost (aper 5) pV5 (pzero 5) hWp5 pA6
  have pV4 := (pvert 4 5 (by decide)).trans (Nat.add_le_add pV5 (Nat.le.intro (split 5)))
  have pA4 := layerCost (aper 4) pV4 (pzero 4) hWp4 pA5
  have pV3 := (pvert 3 4 (by decide)).trans (Nat.add_le_add pV4 (Nat.le.intro (split 4)))
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 pA4
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : ((((((((((((((0+a 13)+a 12)+a 11)+a 10)+a 9)+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ (((((((((((((((bp 14+b 13)+b 12)+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have hWq : (bq 14+b 15) ≤ 6 := le_trans (Nat.le_add_left _ _) hcap
  have hWq15 := le_trans (Nat.le_add_right _ _) hWq
  have qV15 : q 15 ≤ bq 14 := (qvert 14 15 (by decide)).trans (by rw [hq, Nat.zero_add])
  have qA15 := layerCost (aqer 15) qV15 (qzero 15) hWq15 (show 0 ≤ (bq 14)^2 from Nat.zero_le _)
  have qDone : (0+a 15) ≤ ((bq 14+b 15))^2 := qA15
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

set_option maxHeartbeats 4000000 in
private lemma numBound_15 (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (ha : a 15 = 0) (hp : p 15 = 0) (hq : q 15 = 0)
    (total : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12+b 13+b 14+b 15 ≤ 6) : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12+a 13+a 14+a 15 ≤ 36 := by
  have hcap : (((((((((((((((bp 15+b 14)+b 13)+b 12)+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + bq 15 ≤ 6 := by
    refine le_trans (Nat.le_of_eq ?_) total
    first | (rw [← split 15]; ac_rfl) | (have e := split 15; omega)
  have hWp : (((((((((((((((bp 15+b 14)+b 13)+b 12)+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) ≤ 6 := le_trans (Nat.le_add_right _ _) hcap
  have hWp0 := le_trans (Nat.le_add_right _ _) hWp
  have hWp1 := le_trans (Nat.le_add_right _ _) hWp0
  have hWp2 := le_trans (Nat.le_add_right _ _) hWp1
  have hWp3 := le_trans (Nat.le_add_right _ _) hWp2
  have hWp4 := le_trans (Nat.le_add_right _ _) hWp3
  have hWp5 := le_trans (Nat.le_add_right _ _) hWp4
  have hWp6 := le_trans (Nat.le_add_right _ _) hWp5
  have hWp7 := le_trans (Nat.le_add_right _ _) hWp6
  have hWp8 := le_trans (Nat.le_add_right _ _) hWp7
  have hWp9 := le_trans (Nat.le_add_right _ _) hWp8
  have hWp10 := le_trans (Nat.le_add_right _ _) hWp9
  have hWp11 := le_trans (Nat.le_add_right _ _) hWp10
  have hWp12 := le_trans (Nat.le_add_right _ _) hWp11
  have hWp13 := le_trans (Nat.le_add_right _ _) hWp12
  have hWp14 := le_trans (Nat.le_add_right _ _) hWp13
  have pV14 : p 14 ≤ bp 15 := (pvert 14 15 (by decide)).trans (by rw [hp, Nat.zero_add])
  have pA14 := layerCost (aper 14) pV14 (pzero 14) hWp14 (show 0 ≤ (bp 15)^2 from Nat.zero_le _)
  have pV13 := (pvert 13 14 (by decide)).trans (Nat.add_le_add pV14 (Nat.le.intro (split 14)))
  have pA13 := layerCost (aper 13) pV13 (pzero 13) hWp13 pA14
  have pV12 := (pvert 12 13 (by decide)).trans (Nat.add_le_add pV13 (Nat.le.intro (split 13)))
  have pA12 := layerCost (aper 12) pV12 (pzero 12) hWp12 pA13
  have pV11 := (pvert 11 12 (by decide)).trans (Nat.add_le_add pV12 (Nat.le.intro (split 12)))
  have pA11 := layerCost (aper 11) pV11 (pzero 11) hWp11 pA12
  have pV10 := (pvert 10 11 (by decide)).trans (Nat.add_le_add pV11 (Nat.le.intro (split 11)))
  have pA10 := layerCost (aper 10) pV10 (pzero 10) hWp10 pA11
  have pV9 := (pvert 9 10 (by decide)).trans (Nat.add_le_add pV10 (Nat.le.intro (split 10)))
  have pA9 := layerCost (aper 9) pV9 (pzero 9) hWp9 pA10
  have pV8 := (pvert 8 9 (by decide)).trans (Nat.add_le_add pV9 (Nat.le.intro (split 9)))
  have pA8 := layerCost (aper 8) pV8 (pzero 8) hWp8 pA9
  have pV7 := (pvert 7 8 (by decide)).trans (Nat.add_le_add pV8 (Nat.le.intro (split 8)))
  have pA7 := layerCost (aper 7) pV7 (pzero 7) hWp7 pA8
  have pV6 := (pvert 6 7 (by decide)).trans (Nat.add_le_add pV7 (Nat.le.intro (split 7)))
  have pA6 := layerCost (aper 6) pV6 (pzero 6) hWp6 pA7
  have pV5 := (pvert 5 6 (by decide)).trans (Nat.add_le_add pV6 (Nat.le.intro (split 6)))
  have pA5 := layerCost (aper 5) pV5 (pzero 5) hWp5 pA6
  have pV4 := (pvert 4 5 (by decide)).trans (Nat.add_le_add pV5 (Nat.le.intro (split 5)))
  have pA4 := layerCost (aper 4) pV4 (pzero 4) hWp4 pA5
  have pV3 := (pvert 3 4 (by decide)).trans (Nat.add_le_add pV4 (Nat.le.intro (split 4)))
  have pA3 := layerCost (aper 3) pV3 (pzero 3) hWp3 pA4
  have pV2 := (pvert 2 3 (by decide)).trans (Nat.add_le_add pV3 (Nat.le.intro (split 3)))
  have pA2 := layerCost (aper 2) pV2 (pzero 2) hWp2 pA3
  have pV1 := (pvert 1 2 (by decide)).trans (Nat.add_le_add pV2 (Nat.le.intro (split 2)))
  have pA1 := layerCost (aper 1) pV1 (pzero 1) hWp1 pA2
  have pV0 := (pvert 0 1 (by decide)).trans (Nat.add_le_add pV1 (Nat.le.intro (split 1)))
  have pA0 := layerCost (aper 0) pV0 (pzero 0) hWp0 pA1
  have pDone : (((((((((((((((0+a 14)+a 13)+a 12)+a 11)+a 10)+a 9)+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((((((((((((bp 15+b 14)+b 13)+b 12)+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
  have qDone : 0 ≤ (bq 15)^2 := Nat.zero_le _
  have hs := joinSides pDone qDone hcap
  clear * - hs ha
  refine le_trans (Nat.le_of_eq ?_) hs
  first | (rw [ha]; ac_rfl) | (rw [ha]; simp only [Nat.zero_add, Nat.add_zero]; ac_rfl) | omega

private lemma numBound (a b p q bp bq : Fin 16 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 18 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 18 → a i = 0)
    (pvert : ∀ i j : Fin 16, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 16, j.val=i.val+1 → q j ≤ q i + bq i)
    (zero : ∃ i, a i = 0 ∧ p i = 0 ∧ q i = 0)
    (total : ∑ i, b i ≤ 6) : ∑ i, a i ≤ 36 := by
  rw [sumK] at total
  rw [sumK]
  rcases zero with ⟨i,ha,hp,hq⟩
  fin_cases i
  · exact numBound_0 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_1 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_2 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_3 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_4 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_5 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_6 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_7 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_8 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_9 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_10 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_11 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_12 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_13 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_14 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total
  · exact numBound_15 a b p q bp bq split aper aqer pzero qzero pvert qvert ha hp hq total

theorem sideCount (S B P : Finset (Fin 36)) (f : Fin 36 → Fin 36)
    (inj : Function.Injective f) (flip : ∀ c, c ∉ P → f c ∈ P)
    (closed : ∀ c ∈ S, f c ∈ S ∪ B) :
    S.card ≤ 2 * (S ∩ P).card + B.card := by
  have sub : (S \ P).image f ⊆ (S ∩ P) ∪ B := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hs, hp⟩ := Finset.mem_sdiff.mp hc
    rcases Finset.mem_union.mp (closed c hs) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, flip _ hp⟩)
    · exact Finset.mem_union_right _ h
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ inj] at bound
  have parts := Finset.card_sdiff_add_card_inter S P
  omega

theorem rowUniform (S B : Finset (Fin 36)) (f : Fin 36 → Fin 36)
    (reach : ∀ c d, ∃ n : Fin 36, f^[n.val] c = d)
    (closed : ∀ c ∈ S, f c ∈ S ∪ B) (hB : B.card = 0) :
    S = ∅ ∨ S = Finset.univ := by
  rcases S.eq_empty_or_nonempty with h | ⟨c, hc⟩
  · exact Or.inl h
  right
  have step (x : Fin 36) (hx : x ∈ S) : f x ∈ S := by
    simpa only [Finset.card_eq_zero.mp hB, Finset.union_empty] using closed x hx
  have steps (n : ℕ) : f^[n] c ∈ S := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  apply Finset.eq_univ_of_forall
  intro d
  obtain ⟨n, rfl⟩ := reach c d
  exact steps n.val

private theorem vertCount (S T B P : Finset (Fin 36))
    (h : ∀ c ∈ P, c ∈ S → c ∈ T ∪ B) :
    (S ∩ P).card ≤ (T ∩ P).card + (B ∩ P).card := by
  apply le_trans (Finset.card_le_card (t := (T ∩ P) ∪ (B ∩ P)) ?_) (Finset.card_union_le _ _)
  intro c hc
  obtain ⟨hs,hp⟩ := Finset.mem_inter.mp hc
  rcases Finset.mem_union.mp (h c hp hs) with ht | hb
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht,hp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb,hp⟩)

private theorem emptyBound (S B : Fin 16 → Finset (Fin 36))
    (P : Finset (Fin 36)) (hp : P.card = 18) (hq : (Finset.univ \ P).card = 18)
    (f : Fin 36 → Fin 36) (inj : Function.Injective f)
    (flip : ∀ c, f c ∈ P ↔ c ∉ P)
    (reach : ∀ c d, ∃ n : Fin 36, f^[n.val] c = d)
    (hor : ∀ r c, c ∈ S r → f c ∈ S r ∪ B r)
    (down : ∀ (r t : Fin 16), t.val = r.val+1 →
      ∀ c ∈ P, c ∈ S r → c ∈ S t ∪ B t)
    (up : ∀ (r t : Fin 16), t.val = r.val+1 →
      ∀ c ∈ Finset.univ \ P, c ∈ S t → c ∈ S r ∪ B r)
    (zero : ∃ i, S i = ∅) (total : ∑ i, (B i).card ≤ 6) :
    ∑ i, (S i).card ≤ 36 := by
  let Q := Finset.univ \ P
  have qc (c : Fin 36) : c ∈ Q ↔ c ∉ P := by simp [Q]
  have split (i : Fin 16) : (B i ∩ P).card + (B i ∩ Q).card = (B i).card := by
    have h : B i ∩ Q = B i \ P := by ext; simp [Q]
    rw [h,Nat.add_comm,Finset.card_sdiff_add_card_inter]
  apply numBound (fun i => (S i).card) (fun i => (B i).card)
    (fun i => (S i ∩ P).card) (fun i => (S i ∩ Q).card)
    (fun i => (B i ∩ P).card) (fun i => (B i ∩ Q).card) split
  · intro i
    exact sideCount _ _ _ _ inj (fun c => (flip c).mpr) (hor i)
  · intro i
    apply sideCount _ _ _ _ inj _ (hor i)
    intro c hn
    exact (qc _).mpr (fun hf => hn ((qc _).mpr ((flip c).mp hf)))
  · intro i hb hv
    rcases rowUniform (S i) (B i) f reach (hor i) hb with he | he
    · simp [he]
    · simp [he,hp] at hv
  · intro i hb hv
    rcases rowUniform (S i) (B i) f reach (hor i) hb with he | he
    · simp [he]
    · simp [he,Q,hq] at hv
  · exact fun i j hij => vertCount _ _ _ _ (down i j hij)
  · exact fun i j hij => vertCount _ _ _ _ (up i j hij)
  · obtain ⟨i, hi⟩ := zero
    exact ⟨i,by simp [hi]⟩
  · exact total

private theorem east_iter (n : ℕ) (c : Fin 36) : (east^[n] c).val = (c.val + n) % 36 := by
  induction n with
  | zero => have := c.isLt; simp only [Function.iterate_zero, id_eq]; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h : (east (east^[n] c)).val = ((east^[n] c).val + 1) % 36 := rfl
    rw [h, ih]; omega

private theorem west_iter (n : ℕ) (c : Fin 36) : (west^[n] c).val = (c.val + n * 35) % 36 := by
  induction n with
  | zero => have := c.isLt; simp only [Function.iterate_zero, id_eq]; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h : (west (west^[n] c)).val = ((west^[n] c).val + 35) % 36 := rfl
    rw [h, ih]; omega

private theorem eastReachP : ∀ c d : Fin 36, ∃ n : Fin 36, east^[n.val] c = d := by
  intro c d
  refine ⟨⟨(d.val + 36 - c.val) % 36, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
  rw [east_iter]
  have := c.isLt; have := d.isLt
  show (c.val + (d.val + 36 - c.val) % 36) % 36 = d.val
  omega

private theorem westReachP : ∀ c d : Fin 36, ∃ n : Fin 36, west^[n.val] c = d := by
  intro c d
  refine ⟨⟨(c.val + 36 - d.val) % 36, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
  rw [west_iter]
  have := c.isLt; have := d.isLt
  show (c.val + (c.val + 36 - d.val) % 36 * 35) % 36 = d.val
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem rowSeparator (A B U : Fin 16 → Finset (Fin 36))
    (part : ∀ r c, c ∈ A r ∨ c ∈ B r ∨ c ∈ U r)
    (dis : ∀ r, Disjoint (A r) (U r))
    (hor : ∀ r c, c ∈ A r → east c ∉ U r)
    (down : ∀ (r s : Fin 16) (c : Fin 36), s.val = r.val+1 → c.val % 2=0 → c ∈ A r → c ∉ U s)
    (up : ∀ (r s : Fin 16) (c : Fin 36), s.val = r.val+1 → c.val % 2=1 → c ∈ A s → c ∉ U r)
    (ha : 37 ≤ ∑ r, (A r).card) (hu : 37 ≤ ∑ r, (U r).card) : 7 ≤ ∑ r, (B r).card := by
  by_contra! ht
  have total : ∑ i, (B i).card ≤ 6 := by omega
  obtain ⟨i,hi⟩ : ∃ i, (B i).card = 0 := by
    by_contra! hn
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 16)))
      (f := fun _ => 1) (g := fun i => (B i).card) (fun i _ => Nat.one_le_iff_ne_zero.mpr (hn i))
    simp at h
    omega
  let E := Finset.univ.filter (fun c : Fin 36 => c.val % 2=0)
  let O := Finset.univ.filter (fun c : Fin 36 => c.val % 2=1)
  have eastReach := eastReachP
  have westReach := westReachP
  have ca (r : Fin 16) (c : Fin 36) (h : c ∉ U r) : c ∈ A r ∪ B r := by
    rcases part r c with h' | h' | h'
    · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ h'
    · exact absurd h' h
  have cu (r : Fin 16) (c : Fin 36) (h : c ∉ A r) : c ∈ U r ∪ B r := by
    rcases part r c with h' | h' | h'
    · exact absurd h' h
    · exact Finset.mem_union_right _ h'
    · exact Finset.mem_union_left _ h'
  have ah (r c) (hc : c ∈ A r) := ca r _ (hor r c hc)
  rcases rowUniform (A i) (B i) east eastReach (ah i) hi with h | h
  · have bound := emptyBound A B E (by decide) (by decide) east
      (by intro x y h; apply Fin.ext; have := congrArg Fin.val h; simp [east] at this; omega)
      (by decide) eastReach ah
      (fun r t rt c hc ha => ca _ _ (down r t c rt (by simpa [E] using hc) ha))
      (fun r t rt c hc ha => ca _ _ (up r t c rt (by simp [E] at hc; omega) ha))
      ⟨i,h⟩ total
    omega
  · have iu : U i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      exact Finset.disjoint_left.mp (dis i) (by simp [h]) hc
    have ew : ∀ c, east (west c) = c := by decide
    have bound := emptyBound U B O (by decide) (by decide) west
      (by intro x y h; apply Fin.ext; have := congrArg Fin.val h; simp [west] at this; omega)
      (by decide) westReach
      (fun r c hc => cu _ _ (fun ha => (hor r (west c) ha) (by rwa [ew])))
      (fun r t rt c hc hu => cu _ _ (fun ha => up r t c rt (by simpa [O] using hc) ha hu))
      (fun r t rt c hc hu => cu _ _ (fun ha => down r t c rt (by simp [O] at hc; omega) ha hu))
      ⟨i,iu⟩ total
    omega
def SeparatorStatement := ∀ (A B U : Fin 16 → Finset (Fin 36)),
  (∀ r c, c ∈ A r ∨ c ∈ B r ∨ c ∈ U r) →
  (∀ r, Disjoint (A r) (U r)) →
  (∀ r c, c ∈ A r → east c ∉ U r) →
  (∀ (r s : Fin 16) (c : Fin 36), s.val = r.val+1 → c.val % 2=0 → c ∈ A r → c ∉ U s) →
  (∀ (r s : Fin 16) (c : Fin 36), s.val = r.val+1 → c.val % 2=1 → c ∈ A s → c ∉ U r) →
  37 ≤ ∑ r, (A r).card → 37 ≤ ∑ r, (U r).card → 7 ≤ ∑ r, (B r).card

def atCell (r : Fin 16) (c : Fin 36) : Fin 576 := finProdFinEquiv (r,c)

def rowSlice (S : Rows) (r : Fin 16) : Finset (Fin 36) :=
  Finset.univ.filter (fun c => atCell r c ∈ S)

set_option maxRecDepth 10000 in
theorem rowSliceSum (S : Rows) : (∑ r, (rowSlice S r).card) = S.card := by
  let f (i : Fin 576) := if i ∈ S then 1 else 0
  have h : (∑ x : Fin 16 × Fin 36, f (finProdFinEquiv x)) = ∑ i, f i :=
    Equiv.sum_comp (finProdFinEquiv (m := 16) (n := 36)) f
  rw [Fintype.sum_prod_type] at h
  simp [f] at h
  exact h

private theorem atCell_val (r : Fin 16) (c : Fin 36) : (atCell r c).val = c.val + 36 * r.val := rfl

theorem cellIncidence :
    (∀ r c, (atCell r (east c)).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin 16) (c : Fin 36), s.val = r.val+1 → c.val % 2=0 →
      (atCell s c).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin 16) (c : Fin 36), s.val = r.val+1 → c.val % 2=1 →
      (atCell r c).val ∈ supp (atCell s c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r c
    have hc := c.isLt
    have he : (east c).val = (c.val + 1) % 36 := rfl
    rw [supp, tail_succL, Finset.mem_insert, List.mem_toFinset, succL, atCell_val, atCell_val, he]
    right
    rw [List.mem_cons]
    left
    omega
  · intro r s c hrs hpar
    have hc := c.isLt
    have hs := s.isLt
    have hif : ((c.val + 36 * r.val) % 36) % 2 = 0 ∧ (c.val + 36 * r.val) / 36 + 1 < 16 := by
      constructor <;> omega
    rw [supp, tail_succL, Finset.mem_insert, List.mem_toFinset, succL, atCell_val, atCell_val, if_pos hif]
    right
    rw [List.mem_cons]
    right
    rw [List.mem_append]
    left
    exact List.mem_singleton.mpr (by omega)
  · intro r s c hrs hpar
    have hc := c.isLt
    have hs := s.isLt
    have hif : ((c.val + 36 * s.val) % 36) % 2 = 1 ∧ 1 ≤ (c.val + 36 * s.val) / 36 := by
      constructor <;> omega
    rw [supp, tail_succL, Finset.mem_insert, List.mem_toFinset, succL, atCell_val, atCell_val, if_pos hif]
    right
    rw [List.mem_cons]
    right
    rw [List.mem_append]
    right
    exact List.mem_singleton.mpr (by omega)

set_option maxRecDepth 100000 in
theorem hallFromSeparator (sep : SeparatorStatement) : HallBound := by
  intro S hs ht
  let W := S.biUnion supp
  let I : Rows := Finset.univ.filter (fun i => i.val ∈ W)
  let B := I \ S
  let U := (Finset.univ : Rows) \ I
  have sub : S ⊆ I := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_insert_self ..⟩⟩
  have bound : I.card ≤ W.card := by
    rw [← Finset.card_image_of_injective I Fin.val_injective]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hj).2
  have hB : B.card + S.card = I.card := Finset.card_sdiff_add_card_eq_card sub
  have hU : U.card + I.card = 576 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simpa [U] using h
  have large : S.card + 7 ≤ W.card := by
    by_cases h : 37 ≤ U.card
    · have avoid {v w : Fin 576} (hv : v ∈ S) (hw : w.val ∈ supp v) : w ∉ U := by
        intro hwu
        exact (Finset.mem_sdiff.mp hwu).2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨v,hv,hw⟩⟩)
      have cut := sep (rowSlice S) (rowSlice B) (rowSlice U)
      have cut' : 7 ≤ B.card := by
        rw [← rowSliceSum B]
        apply cut
        · intro r c
          simp only [rowSlice, Finset.mem_filter, Finset.mem_univ, true_and, B, U,
            Finset.mem_sdiff]
          tauto
        · intro r
          apply Finset.disjoint_left.mpr
          intro c hc hu
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).2).2
            (sub (Finset.mem_filter.mp hc).2)
        · intro r c hc hu
          exact avoid (Finset.mem_filter.mp hc).2 (cellIncidence.1 r c) (Finset.mem_filter.mp hu).2
        · intro r s c hrs hpar hc hu
          exact avoid (Finset.mem_filter.mp hc).2 (cellIncidence.2.1 r s c hrs hpar)
            (Finset.mem_filter.mp hu).2
        · intro r s c hrs hpar hc hu
          exact avoid (Finset.mem_filter.mp hc).2 (cellIncidence.2.2 r s c hrs hpar)
            (Finset.mem_filter.mp hu).2
        · rwa [rowSliceSum]
        · rwa [rowSliceSum]
      omega
    · omega
  have hp : ({0,1} : Finset ℕ).card = 2 := by decide
  have := Finset.card_le_card_sdiff_add_card (s := W) (t := {0,1})
  change S.card + 5 ≤ (W \ {0,1}).card
  omega


theorem peeling : Peel := fun S P ne bound => peelRows S supp P ne bound

theorem repairing : Repair := by
  intro T m inj inc a
  apply repair T (fun i : Fin 576 => i.val) tail _ m inj inc a
  intro i _
  have hi : i.val < 16 * 36 := i.isLt
  simp [tail, graph, List.getD_eq_getElem?_getD]

end PEqualNP.Outside.L_lib_29685_aux

theorem PEqualNP.Outside.L_lib_29685 : (
  let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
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
  ¬ Der (Cls (Ring 16 36) 0 1) 5 ∅
  ) := by
  exact PEqualNP.Outside.L_lib_29685_aux.finish
    (PEqualNP.Outside.L_lib_29685_aux.hallFromSeparator PEqualNP.Outside.L_lib_29685_aux.rowSeparator)
    PEqualNP.Outside.L_lib_29685_aux.peeling PEqualNP.Outside.L_lib_29685_aux.repairing

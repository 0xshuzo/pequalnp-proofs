import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28685

abbrev Cl := Finset (ℕ × Bool)
abbrev Rows := Finset (Fin 160)

def graph := (List.range (10*16)).map fun (v : ℕ) =>
  ((v / 16) * 16 + (v % 16 + 1) % 16) ::
    ((if (v % 16) % 2 = 0 ∧ v / 16 + 1 < 10 then [v + 16] else []) ++
     (if (v % 16) % 2 = 1 ∧ 1 ≤ v / 16 then [v - 16] else []))

def tail (i : Fin 160) : Finset ℕ := (graph.getD i []).toFinset
def supp (i : Fin 160) : Finset ℕ := insert (i:ℕ) (tail i)
def units (a : ℕ → Bool) := a 0 = true ∧ a 1 = false
def rowOK (a : ℕ → Bool) (i : Fin 160) := ∃ y ∈ tail i, a y = a i
def models (a : ℕ → Bool) (S : Rows) := units a ∧ ∀ i ∈ S, rowOK a i
def satCl (a : ℕ → Bool) (C : Cl) := ∃ p ∈ C, a p.1 = p.2
def entails (S : Rows) (C : Cl) := ∀ a, models a S → satCl a C
def small (C : Cl) := ∃ S : Rows, S.card ≤ 49 ∧ entails S C

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sourceModel (S : Rows) (hs : S.card ≤ 49) : ∃ a, models a S := by
  let holes : Rows := Finset.univ.filter (fun i : Fin 160 =>
    i.val / 16 < 9 ∧ 0 < i.val % 16 ∧ i.val % 2 = 0)
  have hsize : holes.card = 63 := by decide
  obtain ⟨d, hd, hds⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := holes) (by omega)
  let a (x : ℕ) := decide
        (x / 16 > d.val / 16 ∨ x % 16 = 0 ∨ x % 16 > d.val % 16)
  have check : ∀ d ∈ holes, units (fun x : ℕ => decide
        (x / 16 > d.val / 16 ∨ x % 16 = 0 ∨ x % 16 > d.val % 16)) ∧
      ∀ i : Fin 160, i ≠ d → rowOK (fun x : ℕ => decide
        (x / 16 > d.val / 16 ∨ x % 16 = 0 ∨ x % 16 > d.val % 16)) i := by
    unfold units rowOK
    have htail (i : Fin 160) : tail i =
        (((i.val / 16 * 16 + (i.val % 16 + 1) % 16) ::
        ((if i.val % 16 % 2 = 0 ∧ i.val / 16 + 1 < 10 then [i.val + 16] else []) ++
         (if i.val % 16 % 2 = 1 ∧ 1 ≤ i.val / 16 then [i.val - 16] else [])))).toFinset := by
      simp [tail, graph, List.getD_eq_getElem?_getD, i.isLt]
    simp_rw [htail]
    decide +kernel
  exact ⟨a, (check d hd).1, fun i hi => (check d hd).2 i (fun he => hds (he ▸ hi))⟩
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

def HallBound := ∀ S : Rows, 50 ≤ S.card → S.card ≤ 98 →
  S.card + 6 ≤ (S.biUnion supp \ {0,1}).card

def Peel := ∀ (S : Rows) (P : Finset ℕ), S.Nonempty → S.card ≤ (S.biUnion supp \ P).card →
    ∃ T : Rows, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → ℕ, Function.Injective m ∧
      ∀ i : T, m i ∈ supp i ∧ m i ∉ P ∧ ∀ j ∈ S \ T, m i ∉ supp j

def Repair := ∀ (T : Rows) (m : T → ℕ), Function.Injective m → (∀ i : T, m i ∈ supp i) →
  ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range m → b x = a x) ∧ ∀ i ∈ T, rowOK b i

theorem compress (hall : HallBound) (peel : Peel) (repair : Repair)
    (S : Rows) (C : Cl) (hwidth : C.card ≤ 6) (hsize : S.card ≤ 98) (h : entails S C) :
    small C := by
  classical
  let pool := S.powerset.filter (fun T => entails T C)
  have hS : S ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, h⟩
  obtain ⟨U,hU,hmin⟩ := Finset.exists_min_image pool Finset.card ⟨S,hS⟩
  have hu := (Finset.mem_filter.mp hU).2
  have sub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  by_cases sz : U.card ≤ 49
  · exact ⟨U, sz, hu⟩
  have ne : U.Nonempty := Finset.card_pos.mp (by omega)
  let V := C.image Prod.fst
  let P : Finset ℕ := {0,1} ∪ V
  have hb := hall U (by omega) ((Finset.card_le_card sub).trans hsize)
  have hv : V.card ≤ 6 := Finset.card_image_le.trans hwidth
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
    have keepRow (j : Fin 160) (hj : j ∈ U \ T) (y : ℕ) (hy : y ∈ supp j) : b y = a y := by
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
  have gl : graph.length = 160 := by simp [graph]
  rcases hd with ((rfl | rfl) | ⟨w,hw,rfl⟩) | ⟨w,hw,rfl⟩
  · exact ⟨∅, by simp, fun a h => ⟨(0,true), by simp, h.1.1⟩⟩
  · exact ⟨∅, by simp, fun a h => ⟨(1,false), by simp, h.1.2⟩⟩
  · let i : Fin 160 := ⟨w, by omega⟩
    refine ⟨{i}, by simp, ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | false => exact ⟨(w,false), Finset.mem_insert_self .., hw'⟩
    | true => exact ⟨(y,true), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩
  · let i : Fin 160 := ⟨w, by omega⟩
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
        (C1.erase (x,true) ∪ C2.erase (x,false)).card ≤ 6 →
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
  obtain ⟨m,hm,hq⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Q).mp hall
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

def east (c : Fin 16) : Fin 16 := ⟨(c.val+1) % 16, by omega⟩

private def west (c : Fin 16) : Fin 16 := ⟨(c.val+15) % 16, by omega⟩

private lemma layerCost {a v b W area : ℕ} (h : a ≤ 2*v+b) (hv : v ≤ W)
    (hzero : b = 0 → v < 8 → a = 0) (hW : W ≤ 7) (harea : area ≤ W^2) :
    area + a ≤ (W+b)^2 := by
  by_cases hb : b = 0
  · have := hzero hb (by omega)
    subst b
    simp_all
  · have hb1 : 1 ≤ b := by omega
    have hmul := Nat.mul_le_mul_left W hb1
    have hsquare := Nat.mul_le_mul_left b hb1
    nlinarith

private lemma joinSides {a b x y : ℕ} (h : a ≤ x^2) (h' : b ≤ y^2) (hc : x+y ≤ 7) : a+b ≤ 49 := by
  have hsq := Nat.pow_le_pow_left hc 2
  nlinarith only [h, h', hsq, Nat.zero_le (x*y)]

private lemma numBound (a b p q bp bq : Fin 10 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 8 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 8 → a i = 0)
    (pvert : ∀ i j : Fin 10, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 10, j.val=i.val+1 → q j ≤ q i + bq i)
    (zero : ∃ i, a i = 0 ∧ p i = 0 ∧ q i = 0)
    (total : ∑ i, b i ≤ 7) : ∑ i, a i ≤ 49 := by
  have total' : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9 ≤ 7 := by
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using total
  have eqs := And.intro (split 0) (And.intro (split 1) (And.intro (split 2) (And.intro (split 3) (And.intro (split 4) (And.intro (split 5) (And.intro (split 6) (And.intro (split 7) (And.intro (split 8) (split 9)))))))))
  rcases zero with ⟨i,ha,hp,hq⟩
  fin_cases i
  · have hcenter : a 0 = 0 := ha
    have pV0 : p 0 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pDone : 0 ≤ (bp 0)^2 := by omega
    have qV0 : q 0 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV1 : q 1 ≤ bq 0 := by have := qvert 0 1 (by decide); omega
    have qA1 := layerCost (aqer 1) qV1 (qzero 1) (by omega) (show 0 ≤ (bq 0)^2 by omega)
    have qV2 : q 2 ≤ (bq 0+b 1) := by have := qvert 1 2 (by decide); omega
    have qA2 := layerCost (aqer 2) qV2 (qzero 2) (by omega) (qA1)
    have qV3 : q 3 ≤ ((bq 0+b 1)+b 2) := by have := qvert 2 3 (by decide); omega
    have qA3 := layerCost (aqer 3) qV3 (qzero 3) (by omega) (qA2)
    have qV4 : q 4 ≤ (((bq 0+b 1)+b 2)+b 3) := by have := qvert 3 4 (by decide); omega
    have qA4 := layerCost (aqer 4) qV4 (qzero 4) (by omega) (qA3)
    have qV5 : q 5 ≤ ((((bq 0+b 1)+b 2)+b 3)+b 4) := by have := qvert 4 5 (by decide); omega
    have qA5 := layerCost (aqer 5) qV5 (qzero 5) (by omega) (qA4)
    have qV6 : q 6 ≤ (((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5) := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) (qA5)
    have qV7 : q 7 ≤ ((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) (qA6)
    have qV8 : q 8 ≤ (((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) (qA7)
    have qV9 : q 9 ≤ ((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) (qA8)
    have qDone : (((((((((0+a 1)+a 2)+a 3)+a 4)+a 5)+a 6)+a 7)+a 8)+a 9) ≤ ((((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9))^2 := qA9
    have hcap : bp 0 + (((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9) ≤ 7 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 1 = 0 := ha
    have pV1 : p 1 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV0 : p 0 ≤ bp 1 := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) (show 0 ≤ (bp 1)^2 by omega)
    have pDone : (0+a 0) ≤ ((bp 1+b 0))^2 := pA0
    have qV1 : q 1 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV2 : q 2 ≤ bq 1 := by have := qvert 1 2 (by decide); omega
    have qA2 := layerCost (aqer 2) qV2 (qzero 2) (by omega) (show 0 ≤ (bq 1)^2 by omega)
    have qV3 : q 3 ≤ (bq 1+b 2) := by have := qvert 2 3 (by decide); omega
    have qA3 := layerCost (aqer 3) qV3 (qzero 3) (by omega) (qA2)
    have qV4 : q 4 ≤ ((bq 1+b 2)+b 3) := by have := qvert 3 4 (by decide); omega
    have qA4 := layerCost (aqer 4) qV4 (qzero 4) (by omega) (qA3)
    have qV5 : q 5 ≤ (((bq 1+b 2)+b 3)+b 4) := by have := qvert 4 5 (by decide); omega
    have qA5 := layerCost (aqer 5) qV5 (qzero 5) (by omega) (qA4)
    have qV6 : q 6 ≤ ((((bq 1+b 2)+b 3)+b 4)+b 5) := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) (qA5)
    have qV7 : q 7 ≤ (((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) (qA6)
    have qV8 : q 8 ≤ ((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) (qA7)
    have qV9 : q 9 ≤ (((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) (qA8)
    have qDone : ((((((((0+a 2)+a 3)+a 4)+a 5)+a 6)+a 7)+a 8)+a 9) ≤ (((((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9))^2 := qA9
    have hcap : (bp 1+b 0) + ((((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9) ≤ 7 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 2 = 0 := ha
    have pV2 : p 2 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV1 : p 1 ≤ bp 2 := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) (show 0 ≤ (bp 2)^2 by omega)
    have pV0 : p 0 ≤ (bp 2+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) (pA1)
    have pDone : ((0+a 1)+a 0) ≤ (((bp 2+b 1)+b 0))^2 := pA0
    have qV2 : q 2 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV3 : q 3 ≤ bq 2 := by have := qvert 2 3 (by decide); omega
    have qA3 := layerCost (aqer 3) qV3 (qzero 3) (by omega) (show 0 ≤ (bq 2)^2 by omega)
    have qV4 : q 4 ≤ (bq 2+b 3) := by have := qvert 3 4 (by decide); omega
    have qA4 := layerCost (aqer 4) qV4 (qzero 4) (by omega) (qA3)
    have qV5 : q 5 ≤ ((bq 2+b 3)+b 4) := by have := qvert 4 5 (by decide); omega
    have qA5 := layerCost (aqer 5) qV5 (qzero 5) (by omega) (qA4)
    have qV6 : q 6 ≤ (((bq 2+b 3)+b 4)+b 5) := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) (qA5)
    have qV7 : q 7 ≤ ((((bq 2+b 3)+b 4)+b 5)+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) (qA6)
    have qV8 : q 8 ≤ (((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) (qA7)
    have qV9 : q 9 ≤ ((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) (qA8)
    have qDone : (((((((0+a 3)+a 4)+a 5)+a 6)+a 7)+a 8)+a 9) ≤ ((((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9))^2 := qA9
    have hcap : ((bp 2+b 1)+b 0) + (((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9) ≤ 7 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 3 = 0 := ha
    have pV3 : p 3 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV2 : p 2 ≤ bp 3 := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) (show 0 ≤ (bp 3)^2 by omega)
    have pV1 : p 1 ≤ (bp 3+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) (pA2)
    have pV0 : p 0 ≤ ((bp 3+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) (pA1)
    have pDone : (((0+a 2)+a 1)+a 0) ≤ ((((bp 3+b 2)+b 1)+b 0))^2 := pA0
    have qV3 : q 3 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV4 : q 4 ≤ bq 3 := by have := qvert 3 4 (by decide); omega
    have qA4 := layerCost (aqer 4) qV4 (qzero 4) (by omega) (show 0 ≤ (bq 3)^2 by omega)
    have qV5 : q 5 ≤ (bq 3+b 4) := by have := qvert 4 5 (by decide); omega
    have qA5 := layerCost (aqer 5) qV5 (qzero 5) (by omega) (qA4)
    have qV6 : q 6 ≤ ((bq 3+b 4)+b 5) := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) (qA5)
    have qV7 : q 7 ≤ (((bq 3+b 4)+b 5)+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) (qA6)
    have qV8 : q 8 ≤ ((((bq 3+b 4)+b 5)+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) (qA7)
    have qV9 : q 9 ≤ (((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) (qA8)
    have qDone : ((((((0+a 4)+a 5)+a 6)+a 7)+a 8)+a 9) ≤ (((((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8)+b 9))^2 := qA9
    have hcap : (((bp 3+b 2)+b 1)+b 0) + ((((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8)+b 9) ≤ 7 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 4 = 0 := ha
    have pV4 : p 4 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV3 : p 3 ≤ bp 4 := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) (show 0 ≤ (bp 4)^2 by omega)
    have pV2 : p 2 ≤ (bp 4+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) (pA3)
    have pV1 : p 1 ≤ ((bp 4+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) (pA2)
    have pV0 : p 0 ≤ (((bp 4+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) (pA1)
    have pDone : ((((0+a 3)+a 2)+a 1)+a 0) ≤ (((((bp 4+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV4 : q 4 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV5 : q 5 ≤ bq 4 := by have := qvert 4 5 (by decide); omega
    have qA5 := layerCost (aqer 5) qV5 (qzero 5) (by omega) (show 0 ≤ (bq 4)^2 by omega)
    have qV6 : q 6 ≤ (bq 4+b 5) := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) (qA5)
    have qV7 : q 7 ≤ ((bq 4+b 5)+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) (qA6)
    have qV8 : q 8 ≤ (((bq 4+b 5)+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) (qA7)
    have qV9 : q 9 ≤ ((((bq 4+b 5)+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) (qA8)
    have qDone : (((((0+a 5)+a 6)+a 7)+a 8)+a 9) ≤ ((((((bq 4+b 5)+b 6)+b 7)+b 8)+b 9))^2 := qA9
    have hcap : ((((bp 4+b 3)+b 2)+b 1)+b 0) + (((((bq 4+b 5)+b 6)+b 7)+b 8)+b 9) ≤ 7 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 5 = 0 := ha
    have pV5 : p 5 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV4 : p 4 ≤ bp 5 := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) (show 0 ≤ (bp 5)^2 by omega)
    have pV3 : p 3 ≤ (bp 5+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) (pA4)
    have pV2 : p 2 ≤ ((bp 5+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) (pA3)
    have pV1 : p 1 ≤ (((bp 5+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) (pA2)
    have pV0 : p 0 ≤ ((((bp 5+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) (pA1)
    have pDone : (((((0+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((bp 5+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV5 : q 5 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV6 : q 6 ≤ bq 5 := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) (show 0 ≤ (bq 5)^2 by omega)
    have qV7 : q 7 ≤ (bq 5+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) (qA6)
    have qV8 : q 8 ≤ ((bq 5+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) (qA7)
    have qV9 : q 9 ≤ (((bq 5+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) (qA8)
    have qDone : ((((0+a 6)+a 7)+a 8)+a 9) ≤ (((((bq 5+b 6)+b 7)+b 8)+b 9))^2 := qA9
    have hcap : (((((bp 5+b 4)+b 3)+b 2)+b 1)+b 0) + ((((bq 5+b 6)+b 7)+b 8)+b 9) ≤ 7 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 6 = 0 := ha
    have pV6 : p 6 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV5 : p 5 ≤ bp 6 := by have := pvert 5 6 (by decide); omega
    have pA5 := layerCost (aper 5) pV5 (pzero 5) (by omega) (show 0 ≤ (bp 6)^2 by omega)
    have pV4 : p 4 ≤ (bp 6+b 5) := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) (pA5)
    have pV3 : p 3 ≤ ((bp 6+b 5)+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) (pA4)
    have pV2 : p 2 ≤ (((bp 6+b 5)+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) (pA3)
    have pV1 : p 1 ≤ ((((bp 6+b 5)+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) (pA2)
    have pV0 : p 0 ≤ (((((bp 6+b 5)+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) (pA1)
    have pDone : ((((((0+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ (((((((bp 6+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV6 : q 6 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV7 : q 7 ≤ bq 6 := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) (show 0 ≤ (bq 6)^2 by omega)
    have qV8 : q 8 ≤ (bq 6+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) (qA7)
    have qV9 : q 9 ≤ ((bq 6+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) (qA8)
    have qDone : (((0+a 7)+a 8)+a 9) ≤ ((((bq 6+b 7)+b 8)+b 9))^2 := qA9
    have hcap : ((((((bp 6+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + (((bq 6+b 7)+b 8)+b 9) ≤ 7 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 7 = 0 := ha
    have pV7 : p 7 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV6 : p 6 ≤ bp 7 := by have := pvert 6 7 (by decide); omega
    have pA6 := layerCost (aper 6) pV6 (pzero 6) (by omega) (show 0 ≤ (bp 7)^2 by omega)
    have pV5 : p 5 ≤ (bp 7+b 6) := by have := pvert 5 6 (by decide); omega
    have pA5 := layerCost (aper 5) pV5 (pzero 5) (by omega) (pA6)
    have pV4 : p 4 ≤ ((bp 7+b 6)+b 5) := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) (pA5)
    have pV3 : p 3 ≤ (((bp 7+b 6)+b 5)+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) (pA4)
    have pV2 : p 2 ≤ ((((bp 7+b 6)+b 5)+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) (pA3)
    have pV1 : p 1 ≤ (((((bp 7+b 6)+b 5)+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) (pA2)
    have pV0 : p 0 ≤ ((((((bp 7+b 6)+b 5)+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) (pA1)
    have pDone : (((((((0+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((((bp 7+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV7 : q 7 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV8 : q 8 ≤ bq 7 := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) (show 0 ≤ (bq 7)^2 by omega)
    have qV9 : q 9 ≤ (bq 7+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) (qA8)
    have qDone : ((0+a 8)+a 9) ≤ (((bq 7+b 8)+b 9))^2 := qA9
    have hcap : (((((((bp 7+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + ((bq 7+b 8)+b 9) ≤ 7 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 8 = 0 := ha
    have pV8 : p 8 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV7 : p 7 ≤ bp 8 := by have := pvert 7 8 (by decide); omega
    have pA7 := layerCost (aper 7) pV7 (pzero 7) (by omega) (show 0 ≤ (bp 8)^2 by omega)
    have pV6 : p 6 ≤ (bp 8+b 7) := by have := pvert 6 7 (by decide); omega
    have pA6 := layerCost (aper 6) pV6 (pzero 6) (by omega) (pA7)
    have pV5 : p 5 ≤ ((bp 8+b 7)+b 6) := by have := pvert 5 6 (by decide); omega
    have pA5 := layerCost (aper 5) pV5 (pzero 5) (by omega) (pA6)
    have pV4 : p 4 ≤ (((bp 8+b 7)+b 6)+b 5) := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) (pA5)
    have pV3 : p 3 ≤ ((((bp 8+b 7)+b 6)+b 5)+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) (pA4)
    have pV2 : p 2 ≤ (((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) (pA3)
    have pV1 : p 1 ≤ ((((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) (pA2)
    have pV0 : p 0 ≤ (((((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) (pA1)
    have pDone : ((((((((0+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ (((((((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV8 : q 8 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV9 : q 9 ≤ bq 8 := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) (show 0 ≤ (bq 8)^2 by omega)
    have qDone : (0+a 9) ≤ ((bq 8+b 9))^2 := qA9
    have hcap : ((((((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + (bq 8+b 9) ≤ 7 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 9 = 0 := ha
    have pV9 : p 9 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV8 : p 8 ≤ bp 9 := by have := pvert 8 9 (by decide); omega
    have pA8 := layerCost (aper 8) pV8 (pzero 8) (by omega) (show 0 ≤ (bp 9)^2 by omega)
    have pV7 : p 7 ≤ (bp 9+b 8) := by have := pvert 7 8 (by decide); omega
    have pA7 := layerCost (aper 7) pV7 (pzero 7) (by omega) (pA8)
    have pV6 : p 6 ≤ ((bp 9+b 8)+b 7) := by have := pvert 6 7 (by decide); omega
    have pA6 := layerCost (aper 6) pV6 (pzero 6) (by omega) (pA7)
    have pV5 : p 5 ≤ (((bp 9+b 8)+b 7)+b 6) := by have := pvert 5 6 (by decide); omega
    have pA5 := layerCost (aper 5) pV5 (pzero 5) (by omega) (pA6)
    have pV4 : p 4 ≤ ((((bp 9+b 8)+b 7)+b 6)+b 5) := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) (pA5)
    have pV3 : p 3 ≤ (((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) (pA4)
    have pV2 : p 2 ≤ ((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) (pA3)
    have pV1 : p 1 ≤ (((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) (pA2)
    have pV0 : p 0 ≤ ((((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) (pA1)
    have pDone : (((((((((0+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV9 : q 9 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qDone : 0 ≤ (bq 9)^2 := by omega
    have hcap : (((((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + bq 9 ≤ 7 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega

theorem sideCount (S B P : Finset (Fin 16)) (f : Fin 16 → Fin 16)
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

theorem rowUniform (S B : Finset (Fin 16)) (f : Fin 16 → Fin 16)
    (reach : ∀ c d, ∃ n : Fin 16, f^[n.val] c = d)
    (closed : ∀ c ∈ S, f c ∈ S ∪ B) (hB : B.card = 0) :
    S = ∅ ∨ S = Finset.univ := by
  rcases S.eq_empty_or_nonempty with h | ⟨c, hc⟩
  · exact Or.inl h
  right
  have step (x : Fin 16) (hx : x ∈ S) : f x ∈ S := by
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

private theorem vertCount (S T B P : Finset (Fin 16))
    (h : ∀ c ∈ P, c ∈ S → c ∈ T ∪ B) :
    (S ∩ P).card ≤ (T ∩ P).card + (B ∩ P).card := by
  apply le_trans (Finset.card_le_card (t := (T ∩ P) ∪ (B ∩ P)) ?_) (Finset.card_union_le _ _)
  intro c hc
  obtain ⟨hs,hp⟩ := Finset.mem_inter.mp hc
  rcases Finset.mem_union.mp (h c hp hs) with ht | hb
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht,hp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb,hp⟩)

private theorem emptyBound (S B : Fin 10 → Finset (Fin 16))
    (P : Finset (Fin 16)) (hp : P.card = 8) (hq : (Finset.univ \ P).card = 8)
    (f : Fin 16 → Fin 16) (inj : Function.Injective f)
    (flip : ∀ c, f c ∈ P ↔ c ∉ P)
    (reach : ∀ c d, ∃ n : Fin 16, f^[n.val] c = d)
    (hor : ∀ r c, c ∈ S r → f c ∈ S r ∪ B r)
    (down : ∀ (r t : Fin 10), t.val = r.val+1 →
      ∀ c ∈ P, c ∈ S r → c ∈ S t ∪ B t)
    (up : ∀ (r t : Fin 10), t.val = r.val+1 →
      ∀ c ∈ Finset.univ \ P, c ∈ S t → c ∈ S r ∪ B r)
    (zero : ∃ i, S i = ∅) (total : ∑ i, (B i).card ≤ 7) :
    ∑ i, (S i).card ≤ 49 := by
  let Q := Finset.univ \ P
  have qc (c : Fin 16) : c ∈ Q ↔ c ∉ P := by simp [Q]
  have split (i : Fin 10) : (B i ∩ P).card + (B i ∩ Q).card = (B i).card := by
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem rowSeparator (A B U : Fin 10 → Finset (Fin 16))
    (part : ∀ r c, c ∈ A r ∨ c ∈ B r ∨ c ∈ U r)
    (dis : ∀ r, Disjoint (A r) (U r))
    (hor : ∀ r c, c ∈ A r → east c ∉ U r)
    (down : ∀ (r s : Fin 10) (c : Fin 16), s.val = r.val+1 → c.val % 2=0 → c ∈ A r → c ∉ U s)
    (up : ∀ (r s : Fin 10) (c : Fin 16), s.val = r.val+1 → c.val % 2=1 → c ∈ A s → c ∉ U r)
    (ha : 50 ≤ ∑ r, (A r).card) (hu : 50 ≤ ∑ r, (U r).card) : 8 ≤ ∑ r, (B r).card := by
  by_contra! ht
  have total : ∑ i, (B i).card ≤ 7 := by omega
  obtain ⟨i,hi⟩ : ∃ i, (B i).card = 0 := by
    by_contra! hn
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 10)))
      (f := fun _ => 1) (g := fun i => (B i).card) (fun i _ => Nat.one_le_iff_ne_zero.mpr (hn i))
    simp at h
    omega
  let E := Finset.univ.filter (fun c : Fin 16 => c.val % 2=0)
  let O := Finset.univ.filter (fun c : Fin 16 => c.val % 2=1)
  have eastReach : ∀ c d, ∃ n : Fin 16, east^[n.val] c = d := by decide
  have westReach : ∀ c d, ∃ n : Fin 16, west^[n.val] c = d := by decide
  have ca (r : Fin 10) (c : Fin 16) (h : c ∉ U r) : c ∈ A r ∪ B r := by
    rcases part r c with h' | h' | h'
    · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ h'
    · contradiction
  have cu (r : Fin 10) (c : Fin 16) (h : c ∉ A r) : c ∈ U r ∪ B r := by
    rcases part r c with h' | h' | h'
    · contradiction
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
def SeparatorStatement := ∀ (A B U : Fin 10 → Finset (Fin 16)),
  (∀ r c, c ∈ A r ∨ c ∈ B r ∨ c ∈ U r) →
  (∀ r, Disjoint (A r) (U r)) →
  (∀ r c, c ∈ A r → east c ∉ U r) →
  (∀ (r s : Fin 10) (c : Fin 16), s.val = r.val+1 → c.val % 2=0 → c ∈ A r → c ∉ U s) →
  (∀ (r s : Fin 10) (c : Fin 16), s.val = r.val+1 → c.val % 2=1 → c ∈ A s → c ∉ U r) →
  50 ≤ ∑ r, (A r).card → 50 ≤ ∑ r, (U r).card → 8 ≤ ∑ r, (B r).card

def atCell (r : Fin 10) (c : Fin 16) : Fin 160 := finProdFinEquiv (r,c)

def rowSlice (S : Rows) (r : Fin 10) : Finset (Fin 16) :=
  Finset.univ.filter (fun c => atCell r c ∈ S)

set_option maxRecDepth 10000 in
theorem rowSliceSum (S : Rows) : (∑ r, (rowSlice S r).card) = S.card := by
  let f (i : Fin 160) := if i ∈ S then 1 else 0
  have h : (∑ x : Fin 10 × Fin 16, f (finProdFinEquiv x)) = ∑ i, f i :=
    Equiv.sum_comp (finProdFinEquiv (m := 10) (n := 16)) f
  rw [Fintype.sum_prod_type] at h
  simp [f] at h
  exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem cellIncidence :
    (∀ r c, (atCell r (east c)).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin 10) (c : Fin 16), s.val = r.val+1 → c.val % 2=0 →
      (atCell s c).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin 10) (c : Fin 16), s.val = r.val+1 → c.val % 2=1 →
      (atCell r c).val ∈ supp (atCell s c)) := by
  decide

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
  have hU : U.card + I.card = 160 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simpa [U] using h
  have large : S.card + 8 ≤ W.card := by
    by_cases h : 50 ≤ U.card
    · have avoid {v w : Fin 160} (hv : v ∈ S) (hw : w.val ∈ supp v) : w ∉ U := by
        intro hwu
        exact (Finset.mem_sdiff.mp hwu).2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨v,hv,hw⟩⟩)
      have cut := sep (rowSlice S) (rowSlice B) (rowSlice U)
      have cut' : 8 ≤ B.card := by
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
  change S.card + 6 ≤ (W \ {0,1}).card
  omega

theorem peeling : Peel := fun S P ne bound => peelRows S supp P ne bound

theorem repairing : Repair := by
  intro T m inj inc a
  apply repair T (fun i : Fin 160 => i.val) tail _ m inj inc a
  intro i _
  have hi : i.val < 10 * 16 := i.isLt
  simp [tail, graph, List.getD_eq_getElem?_getD]

def im (σ : ℕ → ℕ) (C : Cl) : Cl := C.image (fun l => (σ l.1, l.2))

theorem mem_im {σ : ℕ → ℕ} {C : Cl} {l : ℕ × Bool} : l ∈ im σ C ↔ ∃ a ∈ C, (σ a.1, a.2) = l := by
  unfold im
  rw [Finset.mem_image]

theorem im_sub (σ : ℕ → ℕ) (x : ℕ) (b : Bool) (C : Cl) (E : Cl)
    (hE : C.erase (x, b) ⊆ E) : im σ C ⊆ insert (σ x, b) (im σ E) := by
  intro l hl
  obtain ⟨a, ha, rfl⟩ := mem_im.mp hl
  by_cases hax : a = (x, b)
  · subst hax
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_im.mpr ⟨a, hE (Finset.mem_erase.mpr ⟨hax, ha⟩), rfl⟩)

theorem taut_side (σ : ℕ → ℕ) (x : ℕ) (b : Bool) (C E : Cl)
    (sub : im σ C ⊆ insert (σ x, b) (im σ E))
    (ht : ∃ y, (y, true) ∈ im σ C ∧ (y, false) ∈ im σ C)
    (hE : ¬ ∃ y, (y, true) ∈ im σ E ∧ (y, false) ∈ im σ E) :
    (σ x, !b) ∈ im σ E := by
  obtain ⟨y, h1, h2⟩ := ht
  have a1 := sub h1
  have a2 := sub h2
  rw [Finset.mem_insert] at a1 a2
  rcases a1 with a1 | a1
  · rcases a2 with a2 | a2
    · have e1 := (Prod.mk.inj a1).2
      have e2 := (Prod.mk.inj a2).2
      rw [← e1] at e2
      exact absurd e2 (by decide)
    · have e1 := Prod.mk.inj a1
      rw [e1.1] at a2
      rw [← e1.2]
      exact a2
  · rcases a2 with a2 | a2
    · have e2 := Prod.mk.inj a2
      rw [e2.1] at a1
      rw [← e2.2]
      exact a1
    · exact absurd ⟨y, a1, a2⟩ hE

theorem reduce (Fb Fs : List Cl) (σ : ℕ → ℕ) (w : ℕ) (hw : w ≤ 6)
    (hF : ∀ C ∈ Fb, (∃ y, (y, true) ∈ im σ C ∧ (y, false) ∈ im σ C) ∨ ∃ D ∈ Fs, D ⊆ im σ C)
    (hs : ¬ (∀ R : Cl → Prop, (∀ D ∈ Fs, R D) →
      (∀ (C1 C2 : Cl) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 6 →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) → R ∅)) :
    ¬ (∀ R : Cl → Prop, (∀ D ∈ Fb, R D) →
      (∀ (C1 C2 : Cl) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) → R ∅) := by
  intro hb
  apply hs
  intro R hR hcl
  have key := hb (fun C => (∃ y, (y, true) ∈ im σ C ∧ (y, false) ∈ im σ C) ∨ ∃ D, R D ∧ D ⊆ im σ C) ?_ ?_
  · rcases key with ⟨y, hy, _⟩ | ⟨D, hD, hsub⟩
    · obtain ⟨a, ha, _⟩ := mem_im.mp hy
      exact absurd ha (Finset.notMem_empty a)
    · have hD0 : D = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro l hl
        obtain ⟨a, ha, _⟩ := mem_im.mp (hsub hl)
        exact absurd ha (Finset.notMem_empty a)
      rw [hD0] at hD
      exact hD
  · intro C hC
    rcases hF C hC with h | ⟨D, hD, hsub⟩
    · exact Or.inl h
    · exact Or.inr ⟨D, hR D hD, hsub⟩
  · intro C1 C2 x h1 h2 hx1 hx2 hnt hcard
    by_cases htE : ∃ y, (y, true) ∈ im σ (C1.erase (x, true) ∪ C2.erase (x, false)) ∧
        (y, false) ∈ im σ (C1.erase (x, true) ∪ C2.erase (x, false))
    · exact Or.inl htE
    · right
      have sub1 := im_sub σ x true C1 (C1.erase (x, true) ∪ C2.erase (x, false))
        Finset.subset_union_left
      have sub2 := im_sub σ x false C2 (C1.erase (x, true) ∪ C2.erase (x, false))
        Finset.subset_union_right
      rcases h1 with t1 | ⟨D1, hD1, hs1⟩
      · have hxf := taut_side σ x true C1 _ sub1 t1 htE
        rcases h2 with t2 | ⟨D2, hD2, hs2⟩
        · have hxt := taut_side σ x false C2 _ sub2 t2 htE
          exact absurd ⟨σ x, hxt, hxf⟩ htE
        · refine ⟨D2, hD2, fun l hl => ?_⟩
          have h3 := sub2 (hs2 hl)
          rw [Finset.mem_insert] at h3
          rcases h3 with h3 | h3
          · rw [h3]
            exact hxf
          · exact h3
      · rcases h2 with t2 | ⟨D2, hD2, hs2⟩
        · have hxt := taut_side σ x false C2 _ sub2 t2 htE
          refine ⟨D1, hD1, fun l hl => ?_⟩
          have h3 := sub1 (hs1 hl)
          rw [Finset.mem_insert] at h3
          rcases h3 with h3 | h3
          · rw [h3]
            exact hxt
          · exact h3
        · by_cases m1 : (σ x, true) ∈ D1
          · by_cases m2 : (σ x, false) ∈ D2
            · have hsub : D1.erase (σ x, true) ∪ D2.erase (σ x, false) ⊆
                  im σ (C1.erase (x, true) ∪ C2.erase (x, false)) := by
                intro l hl
                rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase] at hl
                rcases hl with ⟨hne, hl⟩ | ⟨hne, hl⟩
                · have h3 := sub1 (hs1 hl)
                  rw [Finset.mem_insert] at h3
                  rcases h3 with h3 | h3
                  · exact absurd h3 hne
                  · exact h3
                · have h3 := sub2 (hs2 hl)
                  rw [Finset.mem_insert] at h3
                  rcases h3 with h3 | h3
                  · exact absurd h3 hne
                  · exact h3
              refine ⟨D1.erase (σ x, true) ∪ D2.erase (σ x, false), hcl D1 D2 (σ x) hD1 hD2 m1 m2 ?_ ?_, hsub⟩
              · rintro ⟨y, hy1, hy2⟩
                exact htE ⟨y, hsub hy1, hsub hy2⟩
              · have c1 := Finset.card_le_card hsub
                have c2 : (im σ (C1.erase (x, true) ∪ C2.erase (x, false))).card ≤
                    (C1.erase (x, true) ∪ C2.erase (x, false)).card := Finset.card_image_le
                exact le_trans (le_trans c1 c2) (le_trans hcard hw)
            · refine ⟨D2, hD2, fun l hl => ?_⟩
              have h3 := sub2 (hs2 hl)
              rw [Finset.mem_insert] at h3
              rcases h3 with h3 | h3
              · rw [h3] at hl
                exact absurd hl m2
              · exact h3
          · refine ⟨D1, hD1, fun l hl => ?_⟩
            have h3 := sub1 (hs1 hl)
            rw [Finset.mem_insert] at h3
            rcases h3 with h3 | h3
            · rw [h3] at hl
              exact absurd hl m1
            · exact h3

def nbr (k m v : ℕ) : List ℕ :=
  ((v / m) * m + (v % m + 1) % m) ::
    ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
     (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ)))

def ringL (k m : ℕ) : List (List ℕ) := (List.range (k * m)).map (fun v => nbr k m v)

def cls (N : List (List ℕ)) (s t : ℕ) : List Cl :=
  ([{(s, true)}, {(t, false)}] : List Cl) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Cl)) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Cl))

theorem ringL_length (k m : ℕ) : (ringL k m).length = k * m := by
  unfold ringL
  rw [List.length_map, List.length_range]

theorem ringL_getD (k m v : ℕ) (hv : v < k * m) : (ringL k m).getD v [] = nbr k m v := by
  unfold ringL
  have h2 : v < ((List.range (k * m)).map (fun v => nbr k m v)).length := by
    rw [List.length_map, List.length_range]
    exact hv
  rw [List.getD_eq_getElem _ _ h2, List.getElem_map, List.getElem_range]

def sig (m : ℕ) (pi : List ℕ) (v : ℕ) : ℕ := min (v / m) 9 * 16 + pi.getD (v % m) 0

def chkRow (k m : ℕ) (pi : List ℕ) (v : ℕ) : Bool :=
  ((nbr k m v).any fun y => sig m pi y == sig m pi v) ||
    (decide (sig m pi v < 10 * 16) &&
      (nbr 10 16 (sig m pi v)).all fun z => (nbr k m v).any fun y => sig m pi y == z)

def chk (k m : ℕ) (pi : List ℕ) : Bool := (List.range (k * m)).all (chkRow k m pi)

theorem row_ok (k m : ℕ) (pi : List ℕ) (v : ℕ) (b : Bool) (hv : v < k * m)
    (h : chkRow k m pi v = true) :
    (∃ y, (y, true) ∈ im (sig m pi) (insert (v, !b) (((ringL k m).getD v []).toFinset.image (fun y => (y, b)))) ∧
      (y, false) ∈ im (sig m pi) (insert (v, !b) (((ringL k m).getD v []).toFinset.image (fun y => (y, b))))) ∨
    ∃ D ∈ cls (ringL 10 16) 0 1,
      D ⊆ im (sig m pi) (insert (v, !b) (((ringL k m).getD v []).toFinset.image (fun y => (y, b)))) := by
  rw [ringL_getD k m v hv]
  have P1 : (sig m pi v, !b) ∈ im (sig m pi) (insert (v, !b) ((nbr k m v).toFinset.image (fun y => (y, b)))) :=
    mem_im.mpr ⟨(v, !b), Finset.mem_insert_self _ _, rfl⟩
  have P2 : ∀ y ∈ nbr k m v,
      (sig m pi y, b) ∈ im (sig m pi) (insert (v, !b) ((nbr k m v).toFinset.image (fun y => (y, b)))) :=
    fun y hy => mem_im.mpr ⟨(y, b), Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨y, List.mem_toFinset.mpr hy, rfl⟩), rfl⟩
  unfold chkRow at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · left
    obtain ⟨y, hy, hyeq⟩ := List.any_eq_true.mp h
    have e : sig m pi y = sig m pi v := beq_iff_eq.mp hyeq
    have P3 := P2 y hy
    rw [e] at P3
    cases b
    · exact ⟨sig m pi v, P1, P3⟩
    · exact ⟨sig m pi v, P3, P1⟩
  · right
    rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
    obtain ⟨hlt, hall⟩ := h
    refine ⟨insert (sig m pi v, !b) (((ringL 10 16).getD (sig m pi v) []).toFinset.image (fun y => (y, b))), ?_, ?_⟩
    · have hr : sig m pi v ∈ List.range (ringL 10 16).length := by
        rw [List.mem_range, ringL_length]
        exact hlt
      unfold cls
      cases b
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨sig m pi v, hr, rfl⟩))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨sig m pi v, hr, rfl⟩))))
    · intro l hl
      rw [ringL_getD 10 16 _ hlt, Finset.mem_insert] at hl
      rcases hl with hl | hl
      · rw [hl]
        exact P1
      · obtain ⟨z, hz, hzl⟩ := Finset.mem_image.mp hl
        obtain ⟨y, hy, hyeq⟩ := List.any_eq_true.mp (hall z (List.mem_toFinset.mp hz))
        have e : sig m pi y = z := beq_iff_eq.mp hyeq
        have P3 := P2 y hy
        rw [e, hzl] at P3
        exact P3

theorem all_ok (k m t : ℕ) (pi : List ℕ) (h0 : sig m pi 0 = 0) (h1 : sig m pi t = 1)
    (hc : chk k m pi = true) :
    ∀ C ∈ cls (ringL k m) 0 t,
      (∃ y, (y, true) ∈ im (sig m pi) C ∧ (y, false) ∈ im (sig m pi) C) ∨
      ∃ D ∈ cls (ringL 10 16) 0 1, D ⊆ im (sig m pi) C := by
  intro C hC
  have hrow : ∀ v, v < k * m → chkRow k m pi v = true := fun v hv =>
    List.all_eq_true.mp hc v (List.mem_range.mpr hv)
  unfold cls at hC
  rw [List.mem_append, List.mem_append] at hC
  rcases hC with (hC | hC) | hC
  · rw [List.mem_cons, List.mem_singleton] at hC
    right
    rcases hC with hC | hC
    · refine ⟨{(0, true)}, ?_, ?_⟩
      · unfold cls
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl List.mem_cons_self)))
      · intro l hl
        rw [Finset.mem_singleton] at hl
        rw [hl, hC]
        exact mem_im.mpr ⟨(0, true), Finset.mem_singleton_self _, by
          show (sig m pi 0, true) = (0, true)
          rw [h0]⟩
    · refine ⟨{(1, false)}, ?_, ?_⟩
      · unfold cls
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      · intro l hl
        rw [Finset.mem_singleton] at hl
        rw [hl, hC]
        exact mem_im.mpr ⟨(t, false), Finset.mem_singleton_self _, by
          show (sig m pi t, false) = (1, false)
          rw [h1]⟩
  · obtain ⟨v, hv, hvC⟩ := List.mem_map.mp hC
    rw [List.mem_range, ringL_length] at hv
    rw [← hvC]
    exact row_ok k m pi v true hv (hrow v hv)
  · obtain ⟨v, hv, hvC⟩ := List.mem_map.mp hC
    rw [List.mem_range, ringL_length] at hv
    rw [← hvC]
    exact row_ok k m pi v false hv (hrow v hv)

theorem base : ¬ (∀ R : Cl → Prop, (∀ D ∈ cls (ringL 10 16) 0 1, R D) →
      (∀ (C1 C2 : Cl) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 6 →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) → R ∅) :=
  finish (hallFromSeparator rowSeparator) peeling repairing

theorem ring_no (k m t w : ℕ) (pi : List ℕ) (hw : w ≤ 6) (h0 : sig m pi 0 = 0)
    (h1 : sig m pi t = 1) (hc : chk k m pi = true) :
    ¬ (∀ R : Cl → Prop, (∀ D ∈ cls (ringL k m) 0 t, R D) →
      (∀ (C1 C2 : Cl) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) → R ∅) :=
  reduce (cls (ringL k m) 0 t) (cls (ringL 10 16) 0 1) (sig m pi) w hw (all_ok k m t pi h0 h1 hc) base

end PEqualNP.Outside.L_lib_28685

theorem PEqualNP.Outside.L_lib_28685 : (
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
  ¬ Der (Cls (Ring 10 16) 0 1) 6 ∅
  ) := by
  exact PEqualNP.Outside.L_lib_28685.ring_no 10 16 1 6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    (by decide) (by decide) (by decide) (by decide +kernel)

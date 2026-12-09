import Mathlib

-- Adapted from lizthegrey’s accepted 9-by-26 ring separator proof in L_lib_28723.

namespace RingWeightedSeven

abbrev Cl := Finset (ℕ × Bool)
abbrev Rows := Finset (Fin 180)

def graph := (List.range (9*20)).map fun (v : ℕ) =>
  ((v / 20) * 20 + (v % 20 + 1) % 20) ::
    ((if (v % 20) % 2 = 0 ∧ v / 20 + 1 < 9 then [v + 20] else []) ++
     (if (v % 20) % 2 = 1 ∧ 1 ≤ v / 20 then [v - 20] else []))

def tail (i : Fin 180) : Finset ℕ := (graph.getD i []).toFinset
def supp (i : Fin 180) : Finset ℕ := insert (i:ℕ) (tail i)
def units (a : ℕ → Bool) := a 0 = true ∧ a 10 = false
def rowOK (a : ℕ → Bool) (i : Fin 180) := ∃ y ∈ tail i, a y = a i
def models (a : ℕ → Bool) (S : Rows) := units a ∧ ∀ i ∈ S, rowOK a i
def satCl (a : ℕ → Bool) (C : Cl) := ∃ p ∈ C, a p.1 = p.2
def entails (S : Rows) (C : Cl) := ∀ a, models a S → satCl a C
def cellWeight : ℕ → ℕ
  | 24 => 1
  | 34 => 1
  | 42 => 7
  | 46 => 7
  | 52 => 7
  | 56 => 7
  | 67 => 2
  | 77 => 2
  | 84 => 7
  | 87 => 5
  | 88 => 5
  | 94 => 7
  | 97 => 5
  | 98 => 5
  | 104 => 5
  | 114 => 5
  | 121 => 2
  | 122 => 5
  | 124 => 5
  | 131 => 2
  | 132 => 5
  | 134 => 5
  | 141 => 5
  | 144 => 3
  | 148 => 2
  | 151 => 5
  | 154 => 3
  | 158 => 2
  | _ => 0

def weight (i : Fin 180) := cellWeight i.val
def mass (S : Rows) := ∑ i ∈ S, weight i

theorem mass_sub {S T : Rows} (h : S ⊆ T) : mass S ≤ mass T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

theorem mass_union (S T : Rows) : mass (S ∪ T) ≤ mass S + mass T := by
  have hu := Finset.sum_union_inter (s₁:=S) (s₂:=T) (f:=weight)
  unfold mass
  omega

set_option maxRecDepth 30000 in
theorem weight_bound : ∀ i : Fin 180, weight i ≤ 7 := by decide

def small (C : Cl) := ∃ S : Rows, mass S ≤ 31 ∧ entails S C

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sourceModel (S : Rows) (hs : mass S ≤ 31) : ∃ a, models a S := by
  let holes : Rows := Finset.univ.filter (fun i : Fin 180 => i.val/20 < 5 ∧ i.val%2=0)
  have hsize : mass holes = 54 := by decide
  obtain ⟨d,hd,hds⟩ : ∃ d ∈ holes, d ∉ S := by
    by_contra! h
    have := mass_sub (S:=holes) (T:=S) (fun i hi => h i hi)
    omega
  let coloring (e : Fin 180) (x : ℕ) : Bool :=
    let spin := e.val%20 < 10
    let j := if spin then (x%20+10)%20 else x%20
    let limit := if spin then e.val%20+10 else e.val%20
    let z := decide (x/20 > e.val/20 ∨ j=0 ∨ j>limit)
    if spin then !z else z
  have check : ∀ e ∈ holes, units (coloring e) ∧ ∀ i : Fin 180, i ≠ e → rowOK (coloring e) i := by
    unfold units rowOK
    have htail (i : Fin 180) : tail i =
        (((i.val / 20 * 20 + (i.val % 20 + 1) % 20) ::
        ((if i.val % 20 % 2 = 0 ∧ i.val / 20 + 1 < 9 then [i.val + 20] else []) ++
         (if i.val % 20 % 2 = 1 ∧ 1 ≤ i.val / 20 then [i.val - 20] else [])))).toFinset := by
      simp [tail, graph, List.getD_eq_getElem?_getD, i.isLt]
    simp_rw [htail]
    decide +kernel
  let a := coloring d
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

def HallBound := ∀ S : Rows, 32 ≤ mass S → mass S ≤ 62 →
  S.card + 7 ≤ (S.biUnion supp \ {0,10}).card

def Peel := ∀ (S : Rows) (P : Finset ℕ), S.Nonempty → S.card ≤ (S.biUnion supp \ P).card →
    ∃ T : Rows, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → ℕ, Function.Injective m ∧
      ∀ i : T, m i ∈ supp i ∧ m i ∉ P ∧ ∀ j ∈ S \ T, m i ∉ supp j

def Repair := ∀ (T : Rows) (m : T → ℕ), Function.Injective m → (∀ i : T, m i ∈ supp i) →
  ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range m → b x = a x) ∧ ∀ i ∈ T, rowOK b i

theorem compress (hall : HallBound) (peel : Peel) (repair : Repair)
    (S : Rows) (C : Cl) (hwidth : C.card ≤ 7) (hsize : mass S ≤ 62) (h : entails S C) :
    small C := by
  classical
  let pool := S.powerset.filter (fun T => entails T C)
  have hS : S ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, h⟩
  obtain ⟨U,hU,hmin⟩ := Finset.exists_min_image pool Finset.card ⟨S,hS⟩
  have hu := (Finset.mem_filter.mp hU).2
  have sub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  by_cases sz : mass U ≤ 31
  · exact ⟨U, sz, hu⟩
  have ne : U.Nonempty := by
    by_contra! he
    simp [he,mass] at sz
  let V := C.image Prod.fst
  let P : Finset ℕ := {0,10} ∪ V
  have hb := hall U (by omega) ((mass_sub sub).trans hsize)
  have hv : V.card ≤ 7 := Finset.card_image_le.trans hwidth
  have bound : U.card ≤ (U.biUnion supp \ P).card := by
    have eqn : U.biUnion supp \ P = (U.biUnion supp \ {0,10}) \ V := by ext; simp [P]; tauto
    rw [eqn]
    have := Finset.le_card_sdiff V (U.biUnion supp \ {0,10})
    omega
  obtain ⟨T,ht,htU,m,hm,hmate⟩ := peel U P ne bound
  have keep : entails (U \ T) C := by
    intro a ha
    obtain ⟨b,hfix,hgood⟩ := repair T m hm (fun i => (hmate i).1) a
    have fixed (x : ℕ) (hx : x ∈ P) : b x = a x := hfix _ (by
      rintro ⟨i,rfl⟩
      exact (hmate i).2.1 hx)
    have keepRow (j : Fin 180) (hj : j ∈ U \ T) (y : ℕ) (hy : y ∈ supp j) : b y = a y := by
      apply hfix
      rintro ⟨i,rfl⟩
      exact (hmate i).2.2 j hj hy
    have modB : models b U := by
      refine ⟨⟨(fixed 0 (by simp [P])).trans ha.1.1, (fixed 10 (by simp [P])).trans ha.1.2⟩,?_⟩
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
  ([{(0,true)}, {(10,false)}] : List Cl) ++
    (List.range graph.length).map (fun w =>
      insert (w,false) ((graph.getD w []).toFinset.image (fun y => (y,true)))) ++
    (List.range graph.length).map (fun w =>
      insert (w,true) ((graph.getD w []).toFinset.image (fun y => (y,false))))

theorem small_inputs : ∀ D ∈ inputList, small D := by
  intro D hd
  simp only [inputList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hd
  have gl : graph.length = 180 := by simp [graph]
  rcases hd with ((rfl | rfl) | ⟨w,hw,rfl⟩) | ⟨w,hw,rfl⟩
  · exact ⟨∅, by simp [mass], fun a h => ⟨(0,true), by simp, h.1.1⟩⟩
  · exact ⟨∅, by simp [mass], fun a h => ⟨(10,false), by simp, h.1.2⟩⟩
  · let i : Fin 180 := ⟨w, by omega⟩
    refine ⟨{i}, by simpa [mass] using (le_trans (weight_bound i) (by decide : 7 ≤ 31)), ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | false => exact ⟨(w,false), Finset.mem_insert_self .., hw'⟩
    | true => exact ⟨(y,true), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩
  · let i : Fin 180 := ⟨w, by omega⟩
    refine ⟨{i}, by simpa [mass] using (le_trans (weight_bound i) (by decide : 7 ≤ 31)), ?_⟩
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
        (C1.erase (x,true) ∪ C2.erase (x,false)).card ≤ 7 →
        R (C1.erase (x,true) ∪ C2.erase (x,false))) → R ∅) := by
  intro der
  have h := der small small_inputs (by
    rintro A B x ⟨S,hs,ha⟩ ⟨T,ht,hb⟩ _ _ _ hw
    apply compress hall peel repair (S ∪ T) _ hw _ (consequence S T A B x ha hb)
    exact (mass_union S T).trans (by omega))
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

theorem peeling : Peel := fun S P ne bound => peelRows S supp P ne bound

theorem repairing : Repair := by
  intro T m inj inc a
  apply repair T (fun i : Fin 180 => i.val) tail _ m inj inc a
  intro i _
  have hi : i.val < 9 * 20 := i.isLt
  simp [tail, graph, List.getD_eq_getElem?_getD]

end RingWeightedSeven

theorem weighted_width_seven_exclusion (h : RingWeightedSeven.HallBound) : (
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
  ¬ Der (Cls (Ring 9 20) 0 10) 7 ∅
  ) := by
  exact RingWeightedSeven.finish
    h
    RingWeightedSeven.peeling RingWeightedSeven.repairing


namespace RingPacked

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 48000000

def cellWeight : ℕ → ℕ
  | 24 => 1
  | 34 => 1
  | 42 => 7
  | 46 => 7
  | 52 => 7
  | 56 => 7
  | 67 => 2
  | 77 => 2
  | 84 => 7
  | 87 => 5
  | 88 => 5
  | 94 => 7
  | 97 => 5
  | 98 => 5
  | 104 => 5
  | 114 => 5
  | 121 => 2
  | 122 => 5
  | 124 => 5
  | 131 => 2
  | 132 => 5
  | 134 => 5
  | 141 => 5
  | 144 => 3
  | 148 => 2
  | 151 => 5
  | 154 => 3
  | 158 => 2
  | _ => 0


def repeatBlock (span base : Nat) : Nat → Nat
  | 0 => base
  | k+1 => let v := repeatBlock span base k
           v ||| (v <<< (span*2^k))

def flag (r : Nat) (pos : Bool) : Nat :=
  let d := 2048 * 2^r
  let ones := 2^d - 1
  repeatBlock (2*d) (if pos then ones <<< d else ones) (8-r)

def valid := repeatBlock 2048 (2^1152-1) 9

def neighbor (j r : Nat) := if j%2=0 then r-1 else min 8 (r+1)

def extra (j r : Nat) (o a b : Bool) : Nat :=
  if b then 0 else if (j=0 ∨ j=10) ∧ r=0 then 1
  else if o then 1 else if (j%2=0 ∧ r=0) ∨ (j%2=1 ∧ r=8) then 0
  else if a then 1 else 0

def row (p j r : Nat) : Nat :=
  let d := 2048 * 2^r
  let lo := p &&& flag r false
  let hi := p &&& flag r true
  let c := hi >>> d
  let even := j%2=0
  let zero := if (j=0 ∨ j=10) ∧ r=0 then (lo ||| c) <<< 128
    else if (even ∧ r=0) ∨ (¬even ∧ r=8) then lo ||| (c <<< 128)
    else let v := if even then r-1 else r+1
         (lo &&& flag v false) ||| (((lo &&& flag v true) ||| c) <<< 128)
  let one := (hi ||| (lo <<< d)) <<< cellWeight (20*r+j)
  (zero ||| one) &&& valid

def listPack (L : List Nat) (v : Nat) := L.foldr (fun s z => (v <<< (2048*s)) ||| z) 0
def badMask := (List.range 9).foldr (fun k z => ((2^31-1) <<< (32+128*k)) ||| z) 0
def flow (P : Nat) := (List.range 180).foldl (fun p z =>
    let j := z/9
    let r := if j%2=0 then z%9 else 8-z%9
    row p j r) P

def safe (L : List Nat) := (flow (listPack L 1) &&& listPack L badMask)=0
def group (i : Nat) : List Nat := (if i < 6 then (if i < 3 then (if i < 1 then [510,511] else (if i < 2 then [0,1,2,4,8] else [254,255,382,383,446,447,478,479,494,495,502,503,506,507,508,509])) else (if i < 4 then [3,5,6,9,10,12,16,17,18,20,24,32,33,34,36,40,48,64,65,66,68,72,80,128,129,130,132,136,144,256,257,258,260,264,272] else (if i < 5 then [126,127,190,191,222,223,238,239,246,247,250,251,252,253,318,319,350,351,366,367,374,375,378,379,380,381,414,415,430,431,438,439,442,443,444,445,462,463,470,471,474,475,476,477,486,487,490,491,492,493,498,499,500,501,504,505] else [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,96,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,160,161,162,164,168,176,192,193,194,196,200,208,259,261,262,265,266,268,273,274,276,280,288,289,290,292,296,304,320,321,322,324,328,336,384,385,386,388,392,400]))) else (if i < 9 then (if i < 7 then [62,63,94,95,110,111,118,119,122,123,124,125,158,159,174,175,182,183,186,187,188,189,206,207,214,215,218,219,220,221,230,231,234,235,236,237,242,243,244,245,248,249,286,287,302,303,310,311,314,315,316,317,334,335,342,343,346,347,348,349,358,359,362,363,364,365,370,371,372,373,376,377,398,399,406,407,410,411,412,413,422,423,426,427,428,429,434,435,436,437,440,441,454,458,459,460,461,466,467,468,469,472,473,482,483,484,485,488,489] else (if i < 8 then [455,496,497] else [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,224,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,352,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,416,417,418,420,424,432,450,452,456,464])) else (if i < 10 then [448,449] else (if i < 11 then [31,47,55,59,61,79,87,91,93,103,107,109,115,117,121,143,151,155,157,167,171,173,179,181,185,199,203,205,211,213,217,227,229,233,271,279,283,285,295,299,301,307,309,313,327,331,333,339,341,345,355,357,361,391,395,397,403,405,409,419,421,425,451,453,457] else [241,369,433,465,480,481]))))
def pick (i : Nat) : Nat := (if i < 256 then (if i < 128 then (if i < 64 then (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then 1 else (if i < 3 then 1 else 3)) else (if i < 6 then (if i < 5 then 1 else 3) else (if i < 7 then 3 else 5))) else (if i < 12 then (if i < 10 then (if i < 9 then 1 else 3) else (if i < 11 then 3 else 5)) else (if i < 14 then (if i < 13 then 3 else 5) else (if i < 15 then 5 else 8)))) else (if i < 24 then (if i < 20 then (if i < 18 then 3 else (if i < 19 then 3 else 5)) else (if i < 22 then (if i < 21 then 3 else 5) else (if i < 23 then 5 else 8))) else (if i < 28 then (if i < 26 then (if i < 25 then 3 else 5) else (if i < 27 then 5 else 8)) else (if i < 30 then (if i < 29 then 5 else 8) else (if i < 31 then 8 else 10))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then 3 else (if i < 35 then 3 else 5)) else (if i < 38 then (if i < 37 then 3 else 5) else (if i < 39 then 5 else 8))) else (if i < 44 then (if i < 42 then (if i < 41 then 3 else 5) else (if i < 43 then 5 else 8)) else (if i < 46 then (if i < 45 then 5 else 8) else (if i < 47 then 8 else 10)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 3 else 5) else (if i < 51 then 5 else 8)) else (if i < 54 then (if i < 53 then 5 else 8) else (if i < 55 then 8 else 10))) else (if i < 60 then (if i < 58 then (if i < 57 then 5 else 8) else (if i < 59 then 8 else 10)) else (if i < 62 then (if i < 61 then 8 else 10) else 6))))) else (if i < 96 then (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then 3 else (if i < 67 then 3 else 5)) else (if i < 70 then (if i < 69 then 3 else 5) else (if i < 71 then 5 else 8))) else (if i < 76 then (if i < 74 then (if i < 73 then 3 else 5) else (if i < 75 then 5 else 8)) else (if i < 78 then (if i < 77 then 5 else 8) else (if i < 79 then 8 else 10)))) else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 3 else 5) else (if i < 83 then 5 else 8)) else (if i < 86 then (if i < 85 then 5 else 8) else (if i < 87 then 8 else 10))) else (if i < 92 then (if i < 90 then (if i < 89 then 5 else 8) else (if i < 91 then 8 else 10)) else (if i < 94 then (if i < 93 then 8 else 10) else 6)))) else (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then 5 else (if i < 99 then 5 else 8)) else (if i < 102 then (if i < 101 then 5 else 8) else (if i < 103 then 8 else 10))) else (if i < 108 then (if i < 106 then (if i < 105 then 5 else 8) else (if i < 107 then 8 else 10)) else (if i < 110 then (if i < 109 then 8 else 10) else 6))) else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 5 else 8) else (if i < 115 then 8 else 10)) else (if i < 118 then (if i < 117 then 8 else 10) else 6)) else (if i < 124 then (if i < 122 then (if i < 121 then 8 else 10) else 6) else (if i < 126 then 6 else 4)))))) else (if i < 192 then (if i < 160 then (if i < 144 then (if i < 136 then (if i < 132 then (if i < 130 then 3 else (if i < 131 then 3 else 5)) else (if i < 134 then (if i < 133 then 3 else 5) else (if i < 135 then 5 else 8))) else (if i < 140 then (if i < 138 then (if i < 137 then 3 else 5) else (if i < 139 then 5 else 8)) else (if i < 142 then (if i < 141 then 5 else 8) else (if i < 143 then 8 else 10)))) else (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 3 else 5) else (if i < 147 then 5 else 8)) else (if i < 150 then (if i < 149 then 5 else 8) else (if i < 151 then 8 else 10))) else (if i < 156 then (if i < 154 then (if i < 153 then 5 else 8) else (if i < 155 then 8 else 10)) else (if i < 158 then (if i < 157 then 8 else 10) else 6)))) else (if i < 176 then (if i < 168 then (if i < 164 then (if i < 162 then 5 else (if i < 163 then 5 else 8)) else (if i < 166 then (if i < 165 then 5 else 8) else (if i < 167 then 8 else 10))) else (if i < 172 then (if i < 170 then (if i < 169 then 5 else 8) else (if i < 171 then 8 else 10)) else (if i < 174 then (if i < 173 then 8 else 10) else 6))) else (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 5 else 8) else (if i < 179 then 8 else 10)) else (if i < 182 then (if i < 181 then 8 else 10) else 6)) else (if i < 188 then (if i < 186 then (if i < 185 then 8 else 10) else 6) else (if i < 190 then 6 else 4))))) else (if i < 224 then (if i < 208 then (if i < 200 then (if i < 196 then (if i < 194 then 5 else (if i < 195 then 5 else 8)) else (if i < 198 then (if i < 197 then 5 else 8) else (if i < 199 then 8 else 10))) else (if i < 204 then (if i < 202 then (if i < 201 then 5 else 8) else (if i < 203 then 8 else 10)) else (if i < 206 then (if i < 205 then 8 else 10) else 6))) else (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 5 else 8) else (if i < 211 then 8 else 10)) else (if i < 214 then (if i < 213 then 8 else 10) else 6)) else (if i < 220 then (if i < 218 then (if i < 217 then 8 else 10) else 6) else (if i < 222 then 6 else 4)))) else (if i < 240 then (if i < 232 then (if i < 228 then (if i < 226 then 8 else (if i < 227 then 8 else 10)) else (if i < 230 then (if i < 229 then 8 else 10) else 6)) else (if i < 236 then (if i < 234 then (if i < 233 then 8 else 10) else 6) else (if i < 238 then 6 else 4))) else (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 8 else 11) else 6) else (if i < 246 then 6 else 4)) else (if i < 252 then (if i < 250 then 6 else 4) else (if i < 254 then 4 else 2))))))) else (if i < 384 then (if i < 320 then (if i < 288 then (if i < 272 then (if i < 264 then (if i < 260 then (if i < 258 then 3 else (if i < 259 then 3 else 5)) else (if i < 262 then (if i < 261 then 3 else 5) else (if i < 263 then 5 else 8))) else (if i < 268 then (if i < 266 then (if i < 265 then 3 else 5) else (if i < 267 then 5 else 8)) else (if i < 270 then (if i < 269 then 5 else 8) else (if i < 271 then 8 else 10)))) else (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then 3 else 5) else (if i < 275 then 5 else 8)) else (if i < 278 then (if i < 277 then 5 else 8) else (if i < 279 then 8 else 10))) else (if i < 284 then (if i < 282 then (if i < 281 then 5 else 8) else (if i < 283 then 8 else 10)) else (if i < 286 then (if i < 285 then 8 else 10) else 6)))) else (if i < 304 then (if i < 296 then (if i < 292 then (if i < 290 then 5 else (if i < 291 then 5 else 8)) else (if i < 294 then (if i < 293 then 5 else 8) else (if i < 295 then 8 else 10))) else (if i < 300 then (if i < 298 then (if i < 297 then 5 else 8) else (if i < 299 then 8 else 10)) else (if i < 302 then (if i < 301 then 8 else 10) else 6))) else (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then 5 else 8) else (if i < 307 then 8 else 10)) else (if i < 310 then (if i < 309 then 8 else 10) else 6)) else (if i < 316 then (if i < 314 then (if i < 313 then 8 else 10) else 6) else (if i < 318 then 6 else 4))))) else (if i < 352 then (if i < 336 then (if i < 328 then (if i < 324 then (if i < 322 then 5 else (if i < 323 then 5 else 8)) else (if i < 326 then (if i < 325 then 5 else 8) else (if i < 327 then 8 else 10))) else (if i < 332 then (if i < 330 then (if i < 329 then 5 else 8) else (if i < 331 then 8 else 10)) else (if i < 334 then (if i < 333 then 8 else 10) else 6))) else (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then 5 else 8) else (if i < 339 then 8 else 10)) else (if i < 342 then (if i < 341 then 8 else 10) else 6)) else (if i < 348 then (if i < 346 then (if i < 345 then 8 else 10) else 6) else (if i < 350 then 6 else 4)))) else (if i < 368 then (if i < 360 then (if i < 356 then (if i < 354 then 8 else (if i < 355 then 8 else 10)) else (if i < 358 then (if i < 357 then 8 else 10) else 6)) else (if i < 364 then (if i < 362 then (if i < 361 then 8 else 10) else 6) else (if i < 366 then 6 else 4))) else (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then 8 else 11) else 6) else (if i < 374 then 6 else 4)) else (if i < 380 then (if i < 378 then 6 else 4) else (if i < 382 then 4 else 2)))))) else (if i < 448 then (if i < 416 then (if i < 400 then (if i < 392 then (if i < 388 then (if i < 386 then 5 else (if i < 387 then 5 else 8)) else (if i < 390 then (if i < 389 then 5 else 8) else (if i < 391 then 8 else 10))) else (if i < 396 then (if i < 394 then (if i < 393 then 5 else 8) else (if i < 395 then 8 else 10)) else (if i < 398 then (if i < 397 then 8 else 10) else 6))) else (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then 5 else 8) else (if i < 403 then 8 else 10)) else (if i < 406 then (if i < 405 then 8 else 10) else 6)) else (if i < 412 then (if i < 410 then (if i < 409 then 8 else 10) else 6) else (if i < 414 then 6 else 4)))) else (if i < 432 then (if i < 424 then (if i < 420 then (if i < 418 then 8 else (if i < 419 then 8 else 10)) else (if i < 422 then (if i < 421 then 8 else 10) else 6)) else (if i < 428 then (if i < 426 then (if i < 425 then 8 else 10) else 6) else (if i < 430 then 6 else 4))) else (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then 8 else 11) else 6) else (if i < 438 then 6 else 4)) else (if i < 444 then (if i < 442 then 6 else 4) else (if i < 446 then 4 else 2))))) else (if i < 480 then (if i < 464 then (if i < 456 then (if i < 452 then (if i < 450 then 9 else (if i < 451 then 8 else 10)) else (if i < 454 then (if i < 453 then 8 else 10) else (if i < 455 then 6 else 7))) else (if i < 460 then (if i < 458 then (if i < 457 then 8 else 10) else 6) else (if i < 462 then 6 else 4))) else (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then 8 else 11) else 6) else (if i < 470 then 6 else 4)) else (if i < 476 then (if i < 474 then 6 else 4) else (if i < 478 then 4 else 2)))) else (if i < 496 then (if i < 488 then (if i < 484 then (if i < 482 then 11 else 6) else (if i < 486 then 6 else 4)) else (if i < 492 then (if i < 490 then 6 else 4) else (if i < 494 then 4 else 2))) else (if i < 504 then (if i < 500 then (if i < 498 then 7 else 4) else (if i < 502 then 4 else 2)) else (if i < 508 then (if i < 506 then 4 else 2) else (if i < 510 then 2 else 0))))))))
private theorem found : ∀ i : Fin 512, pick i.val < 12 ∧ i.val ∈ group (pick i.val) := by decide +kernel
theorem covers (i : Fin 512) : ∃ k : Fin 12, i.val ∈ group k.val :=
 ⟨⟨_,(found i).1⟩,(found i).2⟩
instance (L : List Nat) : Decidable (safe L) := inferInstanceAs (Decidable (_ = _))
private theorem safe0 : safe (group 0) := by decide +kernel
private theorem safe1 : safe (group 1) := by decide +kernel
private theorem safe2 : safe (group 2) := by decide +kernel
private theorem safe3 : safe (group 3) := by decide +kernel
private theorem safe4 : safe (group 4) := by decide +kernel
private theorem safe5 : safe (group 5) := by decide +kernel
private theorem safe6 : safe (group 6) := by decide +kernel
private theorem safe7 : safe (group 7) := by decide +kernel
private theorem safe8 : safe (group 8) := by decide +kernel
private theorem safe9 : safe (group 9) := by decide +kernel
private theorem safe10 : safe (group 10) := by decide +kernel
private theorem safe11 : safe (group 11) := by decide +kernel
theorem all_safe (k : Fin 12) : safe (group k.val) := by
  fin_cases k
  · exact safe0
  · exact safe1
  · exact safe2
  · exact safe3
  · exact safe4
  · exact safe5
  · exact safe6
  · exact safe7
  · exact safe8
  · exact safe9
  · exact safe10
  · exact safe11

def hit (p i : Nat) := p.testBit i = true

private theorem hit_orl {p q i : Nat} (h : hit p i) : hit (p ||| q) i := by
  simp [hit, Nat.testBit_or, (show _ = true from h)]
private theorem hit_orr {p q i : Nat} (h : hit q i) : hit (p ||| q) i := by
  simp [hit, Nat.testBit_or, (show _ = true from h)]
private theorem hit_and {p q i : Nat} (h : hit p i) (g : hit q i) : hit (p &&& q) i := by
  simp [hit, Nat.testBit_and, (show _ = true from h), (show _ = true from g)]
private theorem hit_shl {p i : Nat} (h : hit p i) (d : Nat) : hit (p <<< d) (d+i) := by
  simp [hit, Nat.testBit_shiftLeft, (show _ = true from h)]
private theorem hit_shr {p i d : Nat} (h : hit p (d+i)) : hit (p >>> d) i := by
  simpa [hit,Nat.testBit_shiftRight,Nat.add_comm] using h

private theorem repeat_mem (span base n : Nat) {t i : Nat} (ht : t < 2^n) (hb : hit base i) :
    hit (repeatBlock span base n) (span*t+i) := by
  induction n generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp_all [repeatBlock]
  | succ n ih =>
    by_cases lo : t < 2^n
    · exact hit_orl (ih lo)
    · have hleft : t-2^n < 2^n := by rw [pow_succ] at ht; omega
      have hsum : t = 2^n + (t-2^n) := by omega
      have step := hit_shl (ih hleft) (span*2^n)
      have eqn : span*t+i = span*2^n+(span*(t-2^n)+i) := by
        conv_lhs => rw [hsum]
        ring
      rw [eqn]
      exact hit_orr step

private theorem coord : ∀ r : Fin 9, ∀ s : Fin 512,
    let d := 2048*2^r.val
    let t := s.val/(2*2^r.val)
    let e := 2048*(s.val%2^r.val)
    t < 2^(8-r.val) ∧ e+2048 ≤ d ∧
      2048*s.val = (2*d)*t+(if s.val.testBit r.val then d else 0)+e := by decide +kernel

private theorem flag_hit (r : Fin 9) (s : Fin 512) {u : Nat} (hu : u<2048) :
    hit (flag r.val (s.val.testBit r.val)) (2048*s.val+u) := by
  let d := 2048*2^r.val
  let e := 2048*(s.val%2^r.val)
  let t := s.val/(2*2^r.val)
  obtain ⟨ht,he,eqn⟩ := coord r s
  have v : e+u < d := by change e+2048 ≤ d at he; omega
  have z : hit (2^d-1) (e+u) := by simp [hit,Nat.testBit_two_pow_sub_one,v]
  cases h : s.val.testBit r.val with
  | false =>
    simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at eqn
    change hit (repeatBlock (2*d) (2^d-1) (8-r.val)) _
    have hq := repeat_mem (2*d) (2^d-1) (8-r.val) ht z
    change 2048*s.val = (2*d)*t+e at eqn
    change hit _ ((2*d)*t+(e+u)) at hq
    rwa [eqn,Nat.add_assoc]
  | true =>
    simp only [h, ↓reduceIte] at eqn
    change hit (repeatBlock (2*d) ((2^d-1) <<< d) (8-r.val)) _
    have hq := repeat_mem (2*d) ((2^d-1) <<< d) (8-r.val) ht (hit_shl z d)
    change 2048*s.val = (2*d)*t+d+e at eqn
    change hit _ ((2*d)*t+(d+(e+u))) at hq
    rw [eqn]; simpa only [Nat.add_assoc] using hq

private theorem valid_hit (s : Fin 512) {c w : Nat} (hc : c≤8) (hw : w<128) :
    hit valid (2048*s.val+(128*c+w)) := by
  apply repeat_mem 2048 (2^1152-1) 9 (by exact s.isLt)
  simp [hit,Nat.testBit_two_pow_sub_one,show 128*c+w<1152 by omega]
def clear (s : Fin 512) (r : Fin 9) := s.val - (if s.val.testBit r.val then 2^r.val else 0)
def updated (s : Fin 512) (r : Fin 9) (b : Bool) := clear s r + (if b then 2^r.val else 0)
def inc (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool) : Nat :=
  if b then 0 else if (j=0 ∨ j=10) ∧ r.val=0 then 1
  else if s.val.testBit r.val then 1
  else if (j%2=0 ∧ r.val=0) ∨ (¬j%2=0 ∧ r.val=8) then 0
  else if s.val.testBit (if j%2=0 then r.val-1 else r.val+1) then 1 else 0

private theorem shape : ∀ r : Fin 9, ∀ s : Fin 512,
 s.val = clear s r + (if s.val.testBit r.val then 2^r.val else 0) ∧
 updated s r true < 512 ∧ updated s r false < 512 := by decide +kernel

private theorem step_hit (p : Nat) (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool)
    (c w : Nat) (prev : hit p (2048*s.val+(128*c+w)))
    (hc : c+inc s r j b≤8) (hw : w+(if b then cellWeight (20*r.val+j) else 0)<128) :
    hit (row p j r.val) (2048*updated s r b+(128*(c+inc s r j b)+(w+(if b then cellWeight (20*r.val+j) else 0)))) := by
  let d := 2048*2^r.val
  let lo := p &&& flag r.val false
  let hi := p &&& flag r.val true
  let u := 128*c+w
  have hu : u<2048 := by dsimp [u]; omega
  obtain ⟨orig,lt1,lt0⟩ := shape r s
  have small : updated s r b < 512 := by cases b <;> assumption
  apply hit_and _ (valid_hit ⟨_,small⟩ hc hw)
  have flagOrig := flag_hit r s hu
  cases b with
  | true =>
    apply hit_orr
    have upper : hit (hi ||| (lo <<< d)) (2048*updated s r true+u) := by
      cases h : s.val.testBit r.val with
      | true =>
        have hh := hit_and prev (by simpa [h] using flagOrig)
        simp only [h,↓reduceIte] at orig
        apply hit_orl
        simpa only [hi,updated,Bool.true_eq,↓reduceIte,←orig,u] using hh
      | false =>
        have ll := hit_and prev (by simpa [h] using flagOrig)
        have sh := hit_shl ll d
        simp only [h,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at orig
        apply hit_orr
        have ee : d+(2048*s.val+u) = 2048*updated s r true+u := by simp [updated,←orig,d];ring
        rwa [←ee]
    have lifted := hit_shl upper (cellWeight (20*r.val+j))
    simpa only [inc,Bool.true_eq,↓reduceIte,Nat.add_zero,u, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using lifted
  | false =>
    apply hit_orl
    let zero := hi >>> d
    have zeroOfTrue (old : s.val.testBit r.val=true) : hit zero (2048*clear s r+u) := by
      apply hit_shr
      have hh := hit_and prev (by simpa [old] using flagOrig)
      simp only [old,↓reduceIte] at orig
      have eqn : d+(2048*clear s r+u)=2048*s.val+u := by rw [orig];dsimp [d];ring
      rwa [eqn]
    have loOfFalse (old : s.val.testBit r.val=false) : hit lo (2048*clear s r+u) := by
      have ll := hit_and prev (by simpa [old] using flagOrig)
      simp only [old,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at orig
      simpa only [←orig,lo,u] using ll
    by_cases pin : (j=0 ∨ j=10) ∧ r.val=0
    · simp only [inc,updated,Bool.false_eq_true,↓reduceIte,if_pos pin,Nat.add_zero]
      have hx : hit (lo ||| zero) (2048*clear s r+u) := by
        cases h:s.val.testBit r.val with
        | false => exact hit_orl (loOfFalse h)
        | true => exact hit_orr (zeroOfTrue h)
      have ix : 2048*clear s r + (128*(c+1)+w)=128+(2048*clear s r+u) := by dsimp [u];ring
      rw [ix]
      exact hit_shl hx 128
    · by_cases boundary : (j%2=0 ∧ r.val=0) ∨ (¬j%2=0 ∧ r.val=8)
      · cases h:s.val.testBit r.val with
        | false =>
          simp only [row,pin,boundary,inc,updated,h,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
          exact
            (hit_orl (q:=zero <<< 128) (loOfFalse h))
        | true =>
          have hh := hit_orr (p:=lo) (hit_shl (zeroOfTrue h) 128)
          simp only [row,pin,boundary,inc,updated,h,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
          convert hh using 1 <;> dsimp [u,lo,zero,hi,d] <;> ring
      · let v := if j%2=0 then r.val-1 else r.val+1
        have vlt : v<9 := by dsimp [v]; split <;> omega
        cases h:s.val.testBit r.val with
        | true =>
          have hh := hit_orr (p:=lo &&& flag v false)
            (hit_shl (hit_orr (p:=lo &&& flag v true) (zeroOfTrue h)) 128)
          simp only [row,pin,boundary,inc,updated,h,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
          convert hh using 1 <;> dsimp [u,lo,zero,hi,d,v] <;> ring
        | false =>
          have same : s.val=clear s r := by simpa [h] using orig
          have f := flag_hit (⟨v,vlt⟩ : Fin 9) s hu
          change hit (flag v (s.val.testBit v)) (2048*s.val+u) at f
          rw [same] at f
          cases adj:s.val.testBit v with
          | true =>
            have adj' : (clear s r).testBit v=true := same ▸ adj
            have hh := hit_orr (p:=lo &&& flag v false) (hit_shl
              (hit_orl (q:=zero) (hit_and (loOfFalse h) (by simpa [adj'] using f))) 128)
            simp only [row,pin,boundary,inc,updated,h,Bool.false_eq_true,↓reduceIte,Nat.add_zero,show (if j%2=0 then r.val-1 else r.val+1)=v from rfl,adj]
            convert hh using 1 <;> dsimp [u,lo,zero,hi,d,v] <;> ring
          | false =>
            have adj' : (clear s r).testBit v=false := same ▸ adj
            have hh := hit_orl (q:=((lo &&& flag v true) ||| zero) <<< 128)
              (hit_and (loOfFalse h) (by simpa [adj'] using f))
            simp only [row,pin,boundary,inc,updated,h,Bool.false_eq_true,↓reduceIte,Nat.add_zero,show (if j%2=0 then r.val-1 else r.val+1)=v from rfl,adj]
            exact hh

def charge (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool) :=
 extra j r.val (s.val.testBit r.val) (s.val.testBit (neighbor j r.val)) b

private theorem charge_eq (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool) : charge s r j b=inc s r j b := by
  unfold charge inc extra neighbor
  by_cases even : j%2=0
  · have odd : j%2≠1 := by omega
    simp [even,odd]
  · have odd : j%2=1 := by omega
    by_cases tip : r.val=8
    · simp [even,odd,tip]
    · have h : min 8 (r.val+1)=r.val+1 := by omega
      simp [even,odd,tip,h]
theorem bit_step (p : Nat) (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool)
    (c w : Nat) (prev : hit p (2048*s.val+(128*c+w)))
    (hc : c+charge s r j b ≤ 8) (hw : w+(if b then cellWeight (20*r.val+j) else 0)<128) :
    hit (row p j r.val) (2048*updated s r b+(128*(c+charge s r j b)+(w+(if b then cellWeight (20*r.val+j) else 0)))) := by
  rw [charge_eq] at hc ⊢
  exact step_hit p s r j b c w prev hc hw
private theorem packed_mem (L : List Nat) (v : Nat) {i t : Nat} (hi : i ∈ L) (ht : hit v t) :
    hit (listPack L v) (2048*i+t) := by
  induction L with
  | nil => simp at hi
  | cons a rest ih =>
    rcases List.mem_cons.mp hi with rfl|hr
    · exact hit_orl (hit_shl ht (2048*i))
    · exact hit_orr (ih hr)

private theorem bad_bit : ∀ c : Fin 9, ∀ w : Fin 63, 32≤w.val → hit badMask (128*c.val+w.val) := by
  unfold hit
  decide +kernel

def bits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (bits n (fun k => f (k+1)))

private theorem bits_lt (n : Nat) (f : Nat→Bool) : bits n f < 2^n := by
  induction n generalizing f with
  | zero => simp [bits]
  | succ n ih =>
    have h := ih (fun k => f (k+1))
    rw [bits,pow_succ]
    cases eq : f 0 <;> simp [Nat.bit,eq] <;> omega

private theorem bits_read (n : Nat) (f : Nat→Bool) (i : Nat) (hi : i<n) :
    (bits n f).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [bits,Nat.testBit_bit_zero]
    | succ i => simpa only [bits,Nat.testBit_bit_succ] using ih (fun k => f (k+1)) i (by omega)

private theorem bits_congr (n : Nat) {f g : Nat→Bool} (h : ∀ i<n, f i=g i) :
 bits n f = bits n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [bits,bits,h 0 (by omega)]
    congr 1
    apply ih
    intro i hi
    exact h (i+1) (by omega)

def relabel (x : Fin 180→Bool) (z r : Nat) : Bool :=
  let j := (z/9)%20
  let n := if j%2=0 then r else 8-r
  x ⟨(20*r+(if n<z%9 then j else (j+19)%20))%180,by omega⟩
def rr (z : Nat) : Fin 9 := ⟨if (z/9)%2=0 then z%9 else 8-z%9,by split <;> omega⟩
def site (z : Nat) : Fin 180 := ⟨(20*(rr z).val+z/9)%180,by omega⟩
def node (z r : Nat) : Fin 180 :=
  let j := (z/9)%20
  let n := if j%2=0 then r else 8-r
  ⟨(20*r+(if n<z%9 then j else (j+19)%20))%180,by omega⟩
def word (x : Fin 180→Bool) (z : Nat) : Fin 512 :=
  ⟨bits 9 (fun i=>x (node z i)), bits_lt 9 _⟩
private theorem read_word (x : Fin 180→Bool) (z : Nat) (i : Fin 9) :
 (word x z).val.testBit i.val = x (node z i.val) := bits_read _ _ _ i.isLt

private theorem next_node : ∀ z : Fin 180, ∀ r : Fin 9,
 node (z.val+1) r.val = if r = rr z.val then site z.val else node z.val r.val := by decide +kernel
private theorem node_end : ∀ r : Fin 9, node 180 r.val=node 0 r.val := by decide +kernel
private theorem encoded : ∀ s : Fin 512, bits 9 (fun i => s.val.testBit i) = s.val := by decide +kernel
private theorem updated_xor : ∀ s : Fin 512, ∀ r : Fin 9, ∀ b : Bool,
 updated s r b = if s.val.testBit r.val=b then s.val else s.val ^^^ 2^r.val := by decide +kernel
private theorem updated_read (s : Fin 512) (r : Fin 9) (b : Bool) (i : Fin 9) :
 (updated s r b).testBit i.val = if i=r then b else s.val.testBit i.val := by
  rw [updated_xor]
  by_cases same : i=r
  · subst i
    cases b <;> cases h : s.val.testBit r.val <;> simp [h,Nat.testBit_xor,Nat.testBit_two_pow]
  · have ne : i.val ≠ r.val := fun eq=>same (Fin.ext eq)
    cases b <;> cases h : s.val.testBit r.val <;> simp [h,same,ne,Ne.symm ne,Nat.testBit_xor,Nat.testBit_two_pow]

private theorem word_step (x : Fin 180→Bool) (z : Fin 180) :
 (word x (z.val+1)).val = updated (word x z.val) (rr z.val) (x (site z.val)) := by
  let b := x (site z.val)
  let s := word x z.val
  have lt : updated s (rr z.val) b < 512 := by cases b <;> first | exact (shape _ _).2.1 | exact (shape _ _).2.2
  let t : Fin 512 := ⟨_,lt⟩
  calc
    (word x (z.val+1)).val = bits 9 (fun i => x (node (z.val+1) i)) := rfl
    _ = bits 9 (fun i => t.val.testBit i) := ?_
    _ = t.val := encoded t
  apply bits_congr
  intro i hi
  let j : Fin 9 := ⟨i,hi⟩
  change x (node (z.val+1) j.val) = (updated s (rr z.val) b).testBit j.val
  rw [next_node z j,updated_read]
  by_cases e : j=rr z.val
  · simp [e,b]
  · simp [e,s,read_word]

private theorem word_end (x : Fin 180→Bool) : word x 180 = word x 0 := by
  apply Fin.ext
  exact bits_congr 9 (f := fun i => x (node 180 i)) (g := fun i => x (node 0 i))
    (fun i hi => congrArg x (node_end (⟨i,hi⟩:Fin 9)))

def fee (x : Fin 180→Bool) (z : Nat) := charge (word x z) (rr z) (z/9) (x (site z))
def value (x : Fin 180→Bool) (z : Nat) :=
  if x (site z) then cellWeight (20*(rr z).val+z/9) else 0
def acc (f : Nat→Nat) (k : Nat) := ∑ z ∈ Finset.range k, f z
private theorem acc_sub (f : Nat→Nat) {a b : Nat} (h:a≤b) : acc f a≤acc f b :=
 Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros;omega)
private theorem acc_step (f : Nat→Nat) (z : Nat) : acc f (z+1)=acc f z+f z := by
 simp only [acc,Finset.sum_range_succ]
def path (p : Nat) (k : Nat) := (List.range k).foldl (fun v z=>row v (z/9) (rr z).val) p

private theorem path_start (p : Nat) : path p 0=p := rfl
private theorem path_next (p k : Nat) : path p (k+1)=row (path p k) (k/9) (rr k).val := by
  unfold path
  rw [List.range_succ,List.foldl_append]
  rfl
private theorem path_final (p : Nat) : path p 180 = flow p := by unfold path flow; rfl
private theorem acc_start (f : Nat→Nat) : acc f 0=0 := rfl
private theorem impossible_hit (k : Nat) : ¬hit 0 k := by simp [hit]
private theorem lowbit : hit 1 0 := rfl

section
attribute [local irreducible] row path flow hit listPack updated acc charge badMask
private theorem iterate_rows (W : Nat→Fin 512) (B : Nat→Bool) (E V : Nat→Nat)
    (jump : ∀ k<180,(W (k+1)).val=updated (W k) (rr k) (B k))
    (ec : ∀ k, E k=charge (W k) (rr k) (k/9) (B k))
    (vc : ∀ k, V k=(if B k then cellWeight (20*(rr k).val+k/9) else 0))
    (p : Nat) (initial : hit p (2048*(W 0).val))
    (cost : acc E 180≤8) (weight : acc V 180≤62) :
    ∀ k≤180, hit (path p k) (2048*(W k).val+(128*acc E k+acc V k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa only [path_start,acc_start,Nat.mul_zero,Nat.add_zero] using initial
  | succ k ih =>
    intro hk
    have lt : k<180 := hk
    have ce := (acc_sub E hk).trans cost
    have cv := (acc_sub V hk).trans weight
    rw [acc_step,ec k] at ce
    rw [acc_step,vc k] at cv
    rw [path_next,acc_step,acc_step,jump k lt,ec k,vc k]
    exact bit_step (path p k) (W k) (rr k) (k/9) (B k) (acc E k) (acc V k)
      (ih (Nat.le_of_lt lt)) ce (Nat.lt_of_le_of_lt cv (by decide : 62<128))

private theorem cyclic_rows (W : Nat→Fin 512) (B : Nat→Bool) (E V : Nat→Nat)
    (jump : ∀ k<180,(W (k+1)).val=updated (W k) (rr k) (B k))
    (ec : ∀ k, E k=charge (W k) (rr k) (k/9) (B k))
    (vc : ∀ k, V k=(if B k then cellWeight (20*(rr k).val+k/9) else 0))
    (cycle : W 180=W 0) (g : List Nat) (inside : (W 0).val ∈ g) (safeG : safe g)
    (cost : acc E 180≤8) (low : 32≤acc V 180) (high : acc V 180≤62) : False := by
  have z := packed_mem g 1 (i:=(W 0).val) (t:=0) inside lowbit
  simp only [Nat.add_zero] at z
  have endbit := iterate_rows W B E V jump ec vc _ z cost high 180 (Nat.le_refl _)
  rw [path_final,cycle] at endbit
  let c : Fin 9 := ⟨acc E 180,by omega⟩
  let w : Fin 63 := ⟨acc V 180,by omega⟩
  have m := packed_mem g badMask inside (bad_bit c w low)
  have both := hit_and endbit m
  unfold safe at safeG
  rw [safeG] at both
  exact impossible_hit _ both
end

theorem forbid_trace (x : Fin 180→Bool) (g : List Nat) (inside : (word x 0).val∈g)
    (safeG : safe g) (feasible : acc (fee x) 180 ≤ 8)
    (low : 32≤acc (value x) 180) (high : acc (value x) 180≤62) : False :=
  cyclic_rows (word x) (fun k=> x (site k)) (fee x) (value x)
    (fun k hk=>word_step x ⟨k,hk⟩) (fun _=>rfl) (fun _=>rfl) (word_end x)
    g inside safeG feasible low high

private def inv (i : Fin 180) : Fin 180 := ⟨(9*(i.val%20)+(if (i.val%20)%2=0 then i.val/20 else 8-i.val/20))%180,by omega⟩
private theorem cap_fee (j r : Nat) (o a b : Bool) : extra j r o a b ≤ 1 := by
  unfold extra
  split_ifs <;> decide
private theorem pin_mem : ∀ u : Fin 180, u.val ∈ ({0,10}:Finset Nat) → u ∈ ({0,10}:Finset (Fin 180)) := by decide +kernel
open RingWeightedSeven in
theorem physical_hall (trace : ∀ (x : Fin 180→Bool),
    acc (fee x) 180 ≤ 8 → 32≤acc (value x) 180 → acc (value x) 180≤62 → False) :
    RingWeightedSeven.HallBound := by
  intro S low high
  classical
  let x := fun i : Fin 180 => decide (i∈S)
  let W := S.biUnion RingWeightedSeven.supp
  let I : Finset (Fin 180) := Finset.univ.filter (fun i=>i.val∈W)
  let pins : Finset (Fin 180) := {0,10}
  let bad := (I ∪ pins) \ S
  let f := fun i : Fin 180 => if i∈S then RingWeightedSeven.weight i else 0
  let g := fun i : Fin 180 => if i∈bad then 1 else 0
  have li : ∀ z : Fin 180, inv (site z.val)=z := by decide +kernel
  have ri : ∀ i : Fin 180, site (inv i).val=i := by decide +kernel
  let perm : Fin 180 ≃ Fin 180 := ⟨fun z=>site z.val,inv,li,ri⟩
  have reindex (h : Fin 180→Nat) : (∑ z : Fin 180,h (site z.val))=∑ i,h i := perm.sum_comp h
  have fixture : ∀ z : Fin 180, let r := rr z.val
    let j := z.val/9
    let v := site z.val
    (v.val=20*r.val+j) ∧
    (((j=0 ∨ j=10) ∧ r.val=0) → v=0 ∨ v=10) ∧
    (v.val ∈ RingWeightedSeven.supp (node z.val r.val)) ∧
    (¬((j%2=0 ∧ r.val=0) ∨ (j%2=1 ∧ r.val=8)) →
      v.val ∈ RingWeightedSeven.supp (node z.val (neighbor j r.val))) := by decide +kernel
  have valEq (z : Fin 180) : value x z.val=f (site z.val) := by
    have eqn := (fixture z).1
    dsimp [value,f,x,RingWeightedSeven.weight]
    rw [←eqn]
    simp only [decide_eq_true_eq]
    all_goals rfl
  have weightEq : acc (value x) 180=RingWeightedSeven.mass S := by
    change (∑ i ∈ Finset.range 180, value x i)=_
    rw [←Fin.sum_univ_eq_sum_range]
    simp_rw [valEq]
    rw [reindex]
    simp [f,RingWeightedSeven.mass,←Finset.sum_filter]
  have feeLe (z : Fin 180) : fee x z.val≤g (site z.val) := by
    let r := rr z.val
    let j := z.val/9
    let v := site z.val
    let n := neighbor j r.val
    have nl : n<9 := by dsimp [n,neighbor];split <;>omega
    have old := read_word x z.val r
    have adj := read_word x z.val (⟨n,nl⟩:Fin 9)
    change (word x z.val).val.testBit n = x (node z.val n) at adj
    obtain ⟨_,pin,west,vert⟩ := fixture z
    by_cases here : v∈S
    · have yes : x v=true := by simp [x,here]
      change extra j r.val _ _ (x v)≤g v
      simp [extra,yes]
    have no : x v=false := by simp [x,here]
    have atBad (h : v ∈ I ∪ pins) : g v=1 := by
      have mem : v ∈ bad := Finset.mem_sdiff.mpr ⟨h,here⟩
      exact if_pos mem
    have fromRow (u : Fin 180) (yes : x u=true) (hu : v.val ∈ RingWeightedSeven.supp u) : g v=1 := by
      apply atBad
      apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨u,by simpa [x] using yes,hu⟩⟩
    change extra j r.val ((word x z.val).val.testBit r.val) ((word x z.val).val.testBit n) (x v) ≤ g v
    rw [no, old, adj]
    by_cases pinNow : (j=0 ∨ j=10) ∧ r.val=0
    · have gp := atBad (Finset.mem_union_right _ (by simpa [pins,v] using pin pinNow))
      rw [gp]
      apply cap_fee
    by_cases yo : x (node z.val r.val)=true
    · rw [fromRow _ yo west]
      apply cap_fee
    have fo : x (node z.val r.val)=false := by cases h : x (node z.val r.val) <;> first | rfl | exact False.elim (yo h)
    rw [fo]
    by_cases edge : (j%2=0 ∧ r.val=0) ∨ (j%2=1 ∧ r.val=8)
    · simp only [extra,Bool.false_eq_true,↓reduceIte,if_neg pinNow,if_pos edge,Nat.zero_le]
    by_cases yy : x (node z.val n)=true
    · rw [fromRow _ yy (vert edge)]
      apply cap_fee
    have fa : x (node z.val n)=false := by cases h : x (node z.val n) <;> first | rfl | exact False.elim (yy h)
    rw [fa]
    simp only [extra,Bool.false_eq_true,↓reduceIte,if_neg pinNow,if_neg edge,Nat.zero_le]
  have inequality : acc (fee x) 180≤bad.card := by
    change (∑ i ∈ Finset.range 180, fee x i)≤_
    rw [←Fin.sum_univ_eq_sum_range]
    apply le_trans (Finset.sum_le_sum fun z _=>feeLe z)
    rw [reindex]
    simp [g,←Finset.sum_filter]
  have sub : S ⊆ I ∪ pins := by
    intro i hi
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨i,hi,Finset.mem_insert_self ..⟩⟩)
  have defects := Finset.card_sdiff_add_card_eq_card sub
  have bound : (I \ pins).card ≤ (W \ {0,10}).card := by
    rw [← Finset.card_image_of_injective (I \ pins) Fin.val_injective]
    apply Finset.card_le_card
    intro k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hui,hup⟩ := Finset.mem_sdiff.mp hu
    apply Finset.mem_sdiff.mpr
    refine ⟨(Finset.mem_filter.mp hui).2,?_⟩
    exact fun h => hup (pin_mem u h)
  have eqp : (I ∪ pins) \ pins = I \ pins := by ext; simp; all_goals tauto
  have hpc : pins.card=2 := by change ({0,10}:Finset (Fin 180)).card=2; decide
  have mid := Finset.card_sdiff_add_card_eq_card (show pins ⊆ I ∪ pins from Finset.subset_union_right)
  rw [eqp,hpc] at mid
  by_contra! failure
  change (W \ {0,10}).card < S.card+7 at failure
  change bad.card+S.card=(I ∪ pins).card at defects
  exact trace x (by omega) (by simpa [weightEq] using low) (by simpa [weightEq] using high)

theorem completeHall : RingWeightedSeven.HallBound := by
  apply physical_hall
  intro x fe lo hi
  obtain ⟨k,hk⟩ := covers (word x 0)
  exact forbid_trace x (group k.val) hk (all_safe k) fe lo hi
end RingPacked

theorem ring_width_seven_exclusion : (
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
  ¬ Der (Cls (Ring 9 20) 0 10) 7 ∅
  ) := weighted_width_seven_exclusion RingPacked.completeHall



set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

namespace RingContraction

abbrev Clause := Finset (ℕ × Bool)

def Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

open Finset

def phi (f : ℕ → ℕ) (c : Clause) : Clause := c.image (fun p => (f p.1,p.2))

def regular (z : Clause) : Prop := ∀ p ∈ z, (p.1,!p.2) ∉ z
instance (z : Clause) : Decidable (regular z) := inferInstanceAs (Decidable (∀ p ∈ z, (p.1,!p.2) ∉ z))

private theorem reg_sub {s t : Clause} (h : s⊆t) (hr : regular t) : regular s :=
  fun p hp hc => hr p (h hp) (h hc)

private theorem reg_ins (t : Clause) (hr : regular t) (x : ℕ) (b : Bool)
    (absent : (x,!b)∉t) : regular (insert (x,b) t) := by
  intro p hp hc
  rcases mem_insert.mp hp with rfl|inT
  · rcases mem_insert.mp hc with eq|h
    · cases b <;> simp_all
    · exact absent h
  · rcases mem_insert.mp hc with eq|h
    · rcases p with ⟨j,k⟩
      cases k <;> cases b <;> simp_all
    · exact hr p inT h

private theorem safe_parent (R : Clause → Prop) (D t : Clause) (sub : D⊆t)
    (reg : regular t) (claim : ¬regular D ∨ ∃c,R c ∧ c⊆D) : ∃c,R c ∧ c⊆t := by
  rcases claim with h|⟨c,rc,sc⟩
  · exact (h (reg_sub sub reg)).elim
  · exact ⟨c,rc,sc.trans sub⟩

private theorem push (R : Clause → Prop) (w : ℕ)
    (rule : ∀ P N x, R P → R N → (x,true)∈P → (x,false)∈N →
      (¬ ∃ y : ℕ, (y,true)∈P.erase (x,true)∪N.erase (x,false) ∧
        (y,false)∈P.erase (x,true)∪N.erase (x,false)) →
      (P.erase (x,true)∪N.erase (x,false)).card≤w → R (P.erase (x,true)∪N.erase (x,false)))
    (P N t : Clause) (x : ℕ) (rp : ¬regular P ∨ ∃c,R c ∧ c⊆P)
    (rn : ¬regular N ∨ ∃c,R c ∧ c⊆N)
    (sp : P⊆insert (x,true) t) (sn : N⊆insert (x,false) t)
    (reg : regular t) (cap : t.card≤w) : ∃c,R c ∧ c⊆t := by
  by_cases hp : (x,true) ∈ t
  · exact safe_parent R P t (by simpa [insert_eq_of_mem hp] using sp) reg rp
  by_cases hn : (x,false) ∈ t
  · exact safe_parent R N t (by simpa [insert_eq_of_mem hn] using sn) reg rn
  obtain ⟨p,pR,ps⟩ := safe_parent R P _ sp (reg_ins t reg x true hn) rp
  obtain ⟨n,nR,ns⟩ := safe_parent R N _ sn (reg_ins t reg x false hp) rn
  have pe : p.erase (x,true) ⊆ t := by
    intro j hj
    exact (mem_insert.mp (ps (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  have ne : n.erase (x,false) ⊆ t := by
    intro j hj
    exact (mem_insert.mp (ns (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  by_cases Pp : (x,true)∈p
  · by_cases Nn : (x,false)∈n
    · have sub := union_subset pe ne
      refine ⟨_,rule p n x pR nR Pp Nn ?_ ((card_le_card sub).trans cap),sub⟩
      rintro ⟨v,h₁,h₂⟩
      exact reg (v,true) (sub h₁) (sub h₂)
    · exact ⟨n,nR,by simpa [erase_eq_of_notMem Nn] using ne⟩
  · exact ⟨p,pR,by simpa [erase_eq_of_notMem Pp] using pe⟩

theorem projection (F G : List Clause) (w : ℕ) (f : ℕ → ℕ)
    (axes : ∀ c ∈ F, ¬regular (phi f c) ∨ phi f c ∈ G)
    (proof : Der F w ∅) : Der G w ∅ := by
  intro R ax rule
  let Q := fun c => ¬regular (phi f c) ∨ ∃z,R z ∧ z ⊆ phi f c
  have de : Q ∅ := by
    apply proof Q
    · intro c hc
      rcases axes c hc with h|h
      · exact Or.inl h
      · exact Or.inr ⟨_,ax _ h,Subset.rfl⟩
    · intro p n x hP hN _ _ _ small
      let z := p.erase (x,true) ∪ n.erase (x,false)
      by_cases good : regular (phi f z)
      · apply Or.inr
        apply push R w rule _ _ _ (f x) hP hN _ _ good ((card_image_le).trans small)
        · intro j hj
          rcases mem_image.mp hj with ⟨q,hq,rfl⟩
          by_cases eq : q=(x,true)
          · subst q;exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_union_left _ (mem_erase.mpr ⟨eq,hq⟩)))
        · intro j hj
          rcases mem_image.mp hj with ⟨q,hq,rfl⟩
          by_cases eq : q=(x,false)
          · subst q;exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_union_right _ (mem_erase.mpr ⟨eq,hq⟩)))
      · exact Or.inl good
  change ¬regular (phi f ∅) ∨ ∃z,R z ∧ z⊆phi f ∅ at de
  rcases de with h|⟨z,hz,s⟩
  · exact (h (by simp [regular,phi])).elim
  · have ez : z=∅ := by simpa [phi] using s
    simpa [ez] using hz


end RingContraction
namespace RingContraction

def rowClause (u : Nat) (N : Finset Nat) (b : Bool) : Clause :=
  insert (u,!b) (N.image (fun z=>(z,b)))

private theorem map_clause (f : Nat→Nat) (u : Nat) (N : Finset Nat) (b : Bool) :
    phi f (rowClause u N b)=rowClause (f u) (N.image f) b := by
  unfold phi rowClause
  rw [Finset.image_insert, Finset.image_image, Finset.image_image]
  rfl

private theorem row_member (G : List (List Nat)) (s t u : Nat) (hu : u < G.length) (b : Bool) :
    rowClause u (G.getD u []).toFinset b ∈ Cls G s t := by
  cases b with
  | true =>
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_range.mpr hu)
  | false =>
    apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_range.mpr hu)

theorem covers_graph (F G : List (List Nat)) (s t w : Nat) (f : Nat→Nat)
    (hl : ∀ u < F.length, f u < G.length)
    (hn : ∀ u < F.length, (F.getD u []).toFinset.image f=(G.getD (f u) []).toFinset) :
    Der (Cls F s t) w ∅ → Der (Cls G (f s) (f t)) w ∅ := by
  apply projection _ _ w f
  intro c hc
  apply Or.inr
  unfold Cls at hc
  rcases List.mem_append.mp hc with hs|hnr
  · rcases List.mem_append.mp hs with hpin|hrow
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hpin
      rcases hpin with rfl|rfl <;> simp [phi,Cls]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hrow
      have l := List.mem_range.mp hu
      change phi f (rowClause u _ true) ∈ _
      rw [map_clause,hn u l]
      exact row_member G _ _ _ (hl u l) true
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hnr
    have l := List.mem_range.mp hu
    change phi f (rowClause u _ false) ∈ _
    rw [map_clause,hn u l]
    exact row_member G _ _ _ (hl u l) false

def nbors (k m v : Nat) : List Nat :=
  (v/m*m + (v%m+1)%m) ::
    ((if (v%m)%2=0 ∧ v/m+1<k then [v+m] else []) ++
     (if (v%m)%2=1 ∧ 1≤v/m then [v-m] else []))

private theorem head_tail {u k m : Nat} (h:u < k*m) : (Ring k m).getD u [] = nbors k m u := by
  simp [Ring,nbors,List.getD_eq_getElem?_getD,h]

def wrap (m v : Nat) := v/m*20 + v%m%20

private theorem wrap_rc {m r j : Nat} (h : j < m) : wrap m (r*m+j) = r*20+j%20 := by
  have pos : 0 < m := by omega
  unfold wrap
  rw [Nat.mul_comm r m]
  simp [Nat.mul_add_div pos,Nat.mul_add_mod,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

private theorem wrap_neighbors {height m u : Nat} (mult : 20 ∣ m) (pos : 0 < m) (bound : u < height*m) :
    (nbors height m u).toFinset.image (wrap m)=(nbors height 20 (wrap m u)).toFinset := by
  let r := u/m
  let j := u%m
  have jl : j < m := Nat.mod_lt _ pos
  have rj : r*m+j=u := by dsimp [r,j]; exact Nat.div_add_mod' u m
  have rl : r < height := (Nat.div_lt_iff_lt_mul pos).mpr bound
  have small : j%20<20 := Nat.mod_lt _ (by decide)
  have pj : (j%20)%2=j%2 := Nat.mod_mod_of_dvd j (by decide)
  have inc : ((j+1)%m)%20=(j%20+1)%20 := by
    rw [Nat.mod_mod_of_dvd _ mult]
    omega
  have mapU : wrap m u=r*20+j%20 := rj ▸ wrap_rc jl
  have old : nbors height m u = (r*m+(j+1)%m)::
    ((if j%2=0 ∧ r+1 < height then [u+m] else []) ++ (if j%2=1 ∧ 1≤r then [u-m] else [])) := rfl
  have plus : wrap m (u+m)=(r+1)*20+j%20 := by
    have t : u+m=(r+1)*m+j := by rw [←rj, Nat.add_mul]; omega
    rw [t,wrap_rc jl]
  have minus (hr:1≤r) : wrap m (u-m)=(r-1)*20+j%20 := by
    have t : u-m=(r-1)*m+j := by
      have h : r=(r-1)+1 := by omega
      conv_lhs => rw [←rj]; lhs;lhs;lhs;rw [h]
      rw [Nat.add_mul];simp;omega
    rw [t,wrap_rc jl]
  have target : nbors height 20 (wrap m u)= (r*20+(j%20+1)%20)::
    ((if j%2=0 ∧ r+1 < height then [r*20+j%20+20] else []) ++
     (if j%2=1 ∧ 1≤r then [r*20+j%20-20] else [])) := by
    rw [mapU]
    unfold nbors
    have d : (r*20+j%20)/20=r := by omega
    have q : (r*20+j%20)%20=j%20 := by omega
    rw [d,q,pj]
  rw [old,target]
  have horizontal : wrap m (r*m+(j+1)%m) = r*20+(j%20+1)%20 := by rw [wrap_rc (Nat.mod_lt (j+1) pos),inc]
  have pu : wrap m (u+m)=r*20+j%20+20 := by rw [plus];omega
  have md (hr : 1≤r) : wrap m (u-m)=r*20+j%20-20 := by rw [minus hr];omega
  by_cases up : j%2=0 ∧ r+1 < height
  · have dn : ¬(j%2=1 ∧ 1≤r) := by omega
    simp only [if_pos up,if_neg dn,List.cons_append,List.nil_append,List.toFinset_cons,
       List.toFinset_nil,Finset.image_insert,Finset.image_empty,horizontal,pu]
  · by_cases dn : j%2=1 ∧ 1≤r
    · simp only [if_neg up,if_pos dn,List.cons_append,List.nil_append,List.toFinset_cons,
       List.toFinset_nil,Finset.image_insert,Finset.image_empty,horizontal,md dn.2]
    · simp only [if_neg up,if_neg dn,List.cons_append,List.nil_append,List.toFinset_cons,
       List.toFinset_nil,Finset.image_insert,Finset.image_empty,horizontal]

theorem circular_family (height n a b w : Nat) (hn : n>0) (ha : a%(20*n)%20 = 0) (hb : b%(20*n)%20 = 10) :
    Der (Cls (Ring height (20*n)) (a%(20*n)) (b%(20*n))) w ∅ → Der (Cls (Ring height 20) 0 10) w ∅ := by
  let m := 20*n
  have pos : 0 < m := Nat.mul_pos (by decide) hn
  have mult : 20 ∣ m := dvd_mul_right _ _
  have top (z : Nat) : wrap m (z%m)= z%m%20 := by
    have lt := Nat.mod_lt z pos
    simp only [wrap,Nat.div_eq_of_lt lt,Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt lt]
  intro proof
  have p0 : wrap m (a%m)=0 := (top a).trans ha
  have p1 : wrap m (b%m)=10 := (top b).trans hb
  have heights (u : Nat) (hu : u < height*m) : wrap m u < height*20 := by
    have h := (Nat.div_lt_iff_lt_mul pos).mpr hu
    unfold wrap
    omega
  rw [←p0,←p1]
  apply covers_graph _ _ _ _ _ (wrap m) _ _ proof
  · intro u hu
    simp [Ring] at hu ⊢
    exact heights u hu
  · intro u hu
    simp [Ring] at hu
    rw [head_tail hu,head_tail (heights u hu)]
    exact wrap_neighbors mult pos hu
end RingContraction

namespace RingContraction
private theorem loop_unusable (v : Nat) (N : Finset Nat) (b : Bool) (self : v∈N) :
    ¬regular (rowClause v N b) := by
  intro h
  have head : (v,!b)∈rowClause v N b := Finset.mem_insert_self ..
  have mate : (v,b)∈rowClause v N b :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ self)
  have bad := h (v,!b) head
  apply bad
  simpa using mate

theorem stutter_graph (F G : List (List Nat)) (s t w : Nat) (f : Nat→Nat)
    (hl : ∀ u < F.length, f u < G.length)
    (hn : ∀ u < F.length, f u ∈ (F.getD u []).toFinset.image f ∨
       (F.getD u []).toFinset.image f=(G.getD (f u) []).toFinset) :
    Der (Cls F s t) w ∅ → Der (Cls G (f s) (f t)) w ∅ := by
  apply projection _ _ w f
  have actual (u : Nat) (hu : u<F.length) (b : Bool) :
       ¬regular (phi f (rowClause u (F.getD u []).toFinset b)) ∨
        phi f (rowClause u (F.getD u []).toFinset b) ∈ Cls G (f s) (f t) := by
    rw [map_clause]
    rcases hn u hu with mem|eqn
    · exact Or.inl (loop_unusable _ _ _ mem)
    · rw [eqn]
      exact Or.inr (row_member G _ _ _ (hl u hu) b)
  intro c hc
  unfold Cls at hc
  rcases List.mem_append.mp hc with hs|hnr
  · rcases List.mem_append.mp hs with hpin|hrow
    · apply Or.inr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hpin
      rcases hpin with rfl|rfl <;> simp [phi,Cls]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hrow
      exact actual _ (List.mem_range.mp hu) true
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hnr
    exact actual _ (List.mem_range.mp hu) false

def clip (v : Nat) := min 8 (v/20)*20 + v%20

private theorem clip_neighbors (k u : Nat) (hk : 9≤k) (hu : u<k*20) :
    clip u ∈ (nbors k 20 u).toFinset.image clip ∨
    (nbors k 20 u).toFinset.image clip=(nbors 9 20 (clip u)).toFinset := by
  let r := u/20
  let j := u%20
  let h := r*20 + (j+1)%20
  have rad : (clip u)/20=min 8 r := by dsimp [clip,r];omega
  have col : (clip u)%20=j := by dsimp [clip,j];omega
  have hor : clip h=min 8 r*20+(j+1)%20 := by dsimp [h,clip,j,r];omega
  have ou : nbors k 20 u = h ::
      ((if j%2=0 ∧ r+1<k then [u+20] else []) ++ (if j%2=1 ∧ 1≤r then [u-20] else [])) := rfl
  have tar : nbors 9 20 (clip u) = (min 8 r*20+(j+1)%20) ::
     ((if j%2=0 ∧ min 8 r+1<9 then [clip u+20] else []) ++
      (if j%2=1 ∧ 1 ≤ min 8 r then [clip u-20] else [])) := by unfold nbors; rw [rad,col]
  rw [ou,tar]
  by_cases up : j%2=0 ∧ r+1<k
  · have dn : ¬(j%2=1 ∧ 1≤r) := by omega
    by_cases outer : 8≤r
    · left
      have eqn : clip (u+20)=clip u := by dsimp [clip,r] at *;omega
      simp [up,dn,eqn]
    · right
      have tu : j%2=0 ∧ min 8 r+1<9 := by omega
      have td : ¬(j%2=1 ∧ 1 ≤ min 8 r) := by omega
      have eqn : clip (u+20)=clip u+20 := by dsimp [clip,r] at *;omega
      simp [if_pos up,if_neg dn,if_pos tu,if_neg td,hor,eqn]
  · by_cases dn : j%2=1 ∧ 1≤r
    · by_cases outer : 8<r
      · left
        have eqn : clip (u-20)=clip u := by dsimp [clip,r] at *;omega
        simp [if_neg up,if_pos dn,eqn]
      · right
        have tu : ¬(j%2=0 ∧ min 8 r+1<9) := by omega
        have td : j%2=1 ∧ 1 ≤ min 8 r := by omega
        have eqn : clip (u-20)=clip u-20 := by dsimp [clip,r] at *;omega
        simp [if_neg up,if_pos dn,if_neg tu,if_pos td,hor,eqn]
    · right
      have tu : ¬(j%2=0 ∧ min 8 r+1<9) := by omega
      have td : ¬(j%2=1 ∧ 1 ≤ min 8 r) := by omega
      simp [if_neg up,if_neg dn,if_neg tu,if_neg td,hor]

theorem radial_cover (k w : Nat) (hk : 9≤k) :
    Der (Cls (Ring k 20) 0 10) w ∅ → Der (Cls (Ring 9 20) 0 10) w ∅ := by
  intro pr
  apply stutter_graph _ _ 0 10 w clip _ _ pr
  · intro u _
    simp [Ring,clip]
    omega
  · intro u hu
    simp [Ring] at hu
    have lt : clip u < 9*20 := by unfold clip;omega
    rw [head_tail hu,head_tail lt]
    exact clip_neighbors k u hk hu

theorem width_mono {F : List Clause} {C : Clause} {u v : Nat} (huv : u≤v) (pr : Der F u C) : Der F v C := by
  intro R axioms rule
  apply pr R axioms
  intro P N x hp hn pos neg nt small
  exact rule P N x hp hn pos neg nt (small.trans huv)

theorem width_floor_for_ring_covers (height n a b w : Nat) (hh : 9≤height) (hn : 0<n)
    (ha : a%(20*n)%20=0) (hb : b%(20*n)%20=10)
    (proof : Der (Cls (Ring height (20*n)) (a%(20*n)) (b%(20*n))) w ∅) : 8≤w := by
  by_contra! h
  have circ := circular_family height n a b w hn ha hb proof
  have radial := radial_cover height w hh circ
  exact ring_width_seven_exclusion (width_mono (v:=7) (by omega) radial)
end RingContraction

namespace RingContraction
def ang (a j : Nat) := if j < a then min 10 j else (10 + min 10 (j-(a+a%2)))%20

private theorem ang_lt (a j : Nat) : ang a j < 20 := by unfold ang;split <;>omega

private theorem arc_step (a b j : Nat) (ha : 10≤a) (hb : 10+a%2≤b) (hj : j < a+b) :
    ang a ((j+1)%(a+b)) = ang a j ∨
     (ang a ((j+1)%(a+b))=(ang a j+1)%20 ∧ j%2=(ang a j)%2) := by
  by_cases mid : j+1 < a+b
  · rw [Nat.mod_eq_of_lt mid]
    unfold ang
    simp only [Nat.min_def]
    split_ifs <;> omega
  · have wrap : j+1=a+b := by omega
    rw [wrap,Nat.mod_self]
    unfold ang
    simp only [Nat.min_def]
    split_ifs <;> omega

def arcMap (a b v : Nat) := v/(a+b)*20 + ang a (v%(a+b))
private theorem arcMap_rc {a b r j : Nat} (hj : j < a+b) :
    arcMap a b (r*(a+b)+j)=r*20+ang a j := by
  have pos : 0 < a+b := by omega
  unfold arcMap
  rw [Nat.mul_comm r (a+b)]
  simp [Nat.mul_add_div pos,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj]

private theorem arc_rows (height a b u : Nat) (ha : 10≤a) (hb : 10+a%2≤b) :
    arcMap a b u ∈ (nbors height (a+b) u).toFinset.image (arcMap a b) ∨
    (nbors height (a+b) u).toFinset.image (arcMap a b)=(nbors height 20 (arcMap a b u)).toFinset := by
  let m := a+b
  let r := u/m
  let j := u%m
  let f := arcMap a b
  have pos : 0 < m := by dsimp [m];omega
  have jl : j < m := Nat.mod_lt _ pos
  have rj : r*m+j=u := Nat.div_add_mod' u m
  have old : nbors height m u=(r*m+(j+1)%m)::
    ((if j%2=0 ∧ r+1 < height then [u+m] else [])++(if j%2=1 ∧ 1≤r then [u-m] else [])) := rfl
  have mapU : f u=r*20+ang a j := rj ▸ arcMap_rc jl
  have mapped : f (r*m+(j+1)%m)=r*20+ang a ((j+1)%m) := arcMap_rc (Nat.mod_lt _ pos)
  have small := ang_lt a j
  have div : (f u)/20=r := by rw [mapU];omega
  have mod : (f u)%20=ang a j := by rw [mapU];omega
  change f u ∈ (nbors height m u).toFinset.image f ∨ (nbors height m u).toFinset.image f= (nbors height 20 (f u)).toFinset
  rw [old]
  rcases arc_step a b j ha hb jl with wait|⟨go,par⟩
  · left
    apply Finset.mem_image.mpr
    exact ⟨_,by simp, mapped.trans ((congrArg (fun p=>r*20+p) wait).trans mapU.symm)⟩
  right
  have hor := mapped.trans (congrArg (fun p => r*20+p) go)
  have pu : f (u+m)=f u+20 := by
    have t : u+m=(r+1)*m+j := by rw [←rj,Nat.add_mul];omega
    change arcMap a b (u+m)=f u+20
    rw [t,arcMap_rc jl,mapU];omega
  have md (h : 1≤r) : f (u-m)=f u-20 := by
    have t : u-m=(r-1)*m+j := by
      have h1 : r=(r-1)+1 := by omega
      conv_lhs => rw [←rj]; lhs;lhs;lhs;rw [h1]
      rw [Nat.add_mul];simp;omega
    change arcMap a b (u-m)=f u-20
    rw [t,arcMap_rc jl,mapU];omega
  unfold nbors
  rw [div,mod,←par]
  by_cases up : j%2=0 ∧ r+1 < height
  · have dn : ¬(j%2=1 ∧ 1≤r) := by omega
    simp only [if_pos up,if_neg dn,List.cons_append,List.nil_append,List.toFinset_cons,
      List.toFinset_nil,Finset.image_insert,Finset.image_empty,hor,pu]
  · by_cases dn : j%2=1 ∧ 1≤r
    · simp only [if_neg up,if_pos dn,List.cons_append,List.nil_append,List.toFinset_cons,
       List.toFinset_nil,Finset.image_insert,Finset.image_empty,hor,md dn.2]
    · simp only [if_neg up,if_neg dn,List.cons_append,List.nil_append,List.toFinset_cons,
       List.toFinset_nil,Finset.image_insert,Finset.image_empty,hor]

theorem arch_projection (height a b w : Nat) (ha : 10≤a) (hb : 10+a%2≤b) :
    Der (Cls (Ring height (a+b)) 0 a) w ∅ → Der (Cls (Ring height 20) 0 10) w ∅ := by
  have ma : a < a+b := by omega
  have pos : 0 < a+b := by omega
  have f0 : arcMap a b 0=0 := by simp [arcMap,ang,show 0 < a by omega]
  have fa : arcMap a b a=10 := by
    simp [arcMap,Nat.div_eq_of_lt ma,Nat.mod_eq_of_lt ma,ang]
  have heights (u : Nat) (hu : u < height*(a+b)) : arcMap a b u < height*20 := by
    have hr := (Nat.div_lt_iff_lt_mul pos).mpr hu
    have lab := ang_lt a (u%(a+b))
    unfold arcMap
    omega
  intro pr
  rw [←f0,←fa]
  apply stutter_graph _ _ _ _ w _ _ _ pr
  · intro u hu
    simp [Ring] at hu ⊢
    exact heights u hu
  · intro u hu
    simp [Ring] at hu
    rw [head_tail hu,head_tail (heights u hu)]
    exact arc_rows height a b u ha hb

theorem width_floor_for_long_arcs (height a b w : Nat) (hh : 9≤height) (ha : 10≤a) (hb : 10+a%2≤b)
    (pr : Der (Cls (Ring height (a+b)) 0 a) w ∅) : 8≤w := by
  by_contra! small
  have q := arch_projection height a b w ha hb pr
  have z := radial_cover height w hh q
  exact ring_width_seven_exclusion (width_mono (v:=7) (by omega) z)
end RingContraction

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25828_aux

private abbrev Formula := List (List ℕ)
private abbrev Word := ℕ → Bool
private abbrev Node := ℕ → ℕ → ℕ

private def dig (i v : ℕ) := (i / 2^v) % 2
private def sign (i v : ℕ) := dig i v == 1
private def var (k : ℕ) (N : Node) (r i v : ℕ) := if v=k then r else N v (i % 2^v)
private def code (k : ℕ) (N : Node) (r i v : ℕ) := 2*var k N r i v+dig i v
private def form (k : ℕ) (N : Node) (r : ℕ) : Formula :=
  (List.range (2^k)).map (fun i => (List.range (k+1)).map (code k N r i))
private def bare (k : ℕ) : Formula := form k (fun v _ => v) k

private def value (A : Word) (l : ℕ) := A (l/2) != (l % 2 == 1)
private def nsat (F : Formula) (A : Word) (c : ℕ) :=
  let C := F.getD c []
  ∃ p < C.length, ∃ q < C.length, value A (C.getD p 0)≠value A (C.getD q 0)
private def fails (F : Formula) := ¬∃ A : Word, ∀ c < F.length, nsat F A c
private def minimal (F : Formula) := ∀ c < F.length, ∃ A : Word, ∀ d < F.length, d≠c → nsat F A d
private def image (f : ℕ → ℕ) (l : ℕ) := 2*(f (l/2)/2)+(f (l/2) % 2+l % 2) % 2
private def maps (C F : Formula) (f : ℕ → ℕ) :=
  ∀ c < C.length, ∃ d < F.length, (C.getD c []).map (image f)=F.getD d []
private def square (F : Formula) :=
  (∀ c < F.length, ∀ p < (F.getD c []).length, (F.getD c []).getD p 0 / 2 < F.length) ∧
  ∀ v < F.length, ∃ c < F.length, ∃ p < (F.getD c []).length, (F.getD c []).getD p 0 / 2 = v

private theorem code_bits (k : ℕ) (N : Node) (r i v : ℕ) :
    code k N r i v/2=var k N r i v ∧ code k N r i v % 2=dig i v := by
  unfold code dig
  omega

private theorem top_zero (k i : ℕ) (hi : i < 2^k) : sign i k=false := by
  simp [sign,dig,Nat.div_eq_of_lt hi]

private theorem range_get (m i : ℕ) (h : i < m) {T : Type} (f : ℕ → T) (d : T) :
    ((List.range m).map f).getD i d=f i := by
  have u : i < ((List.range m).map f).length := by simp [h]
  rw [List.getD_eq_getElem _ _ u]
  simp

private theorem form_len (k : ℕ) (N : Node) (r : ℕ) : (form k N r).length=2^k := by simp [form]

private theorem form_row (k : ℕ) (N : Node) (r i : ℕ) (h : i < 2^k) :
    (form k N r).getD i []=(List.range (k+1)).map (code k N r i) := range_get _ _ h _ _

private theorem row_len (k : ℕ) (N : Node) (r i : ℕ) (h : i < 2^k) :
    ((form k N r).getD i []).length=k+1 := by rw [form_row k N r i h,List.length_map,List.length_range]

private theorem read_code (k : ℕ) (N : Node) (r i v : ℕ) (h : i < 2^k) (hv : v<k+1) :
    ((form k N r).getD i []).getD v 0=code k N r i v := by
  rw [form_row k N r i h,range_get _ _ hv]

private theorem code_value (k : ℕ) (N : Node) (r i v : ℕ) (A : Word) :
    value A (code k N r i v) = (A (var k N r i v) != sign i v) := by
  unfold value sign
  rw [(code_bits k N r i v).1,(code_bits k N r i v).2]

private theorem digit_bit (i j : ℕ) : sign i j=i.testBit j := by
  unfold sign dig Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have h : i / 2^j % 2=0 ∨ i / 2^j % 2=1 := by omega
  rcases h with h|h <;> simp [h]

private theorem bit_difference {k i j : ℕ} (hi : i < 2^k) (hj : j < 2^k) (ne : i≠j) :
    ∃ v < k, sign i v≠sign j v := by
  by_contra! h
  apply ne
  apply Nat.eq_of_testBit_eq
  intro v
  by_cases vlt : v < k
  · simpa only [digit_bit] using h v vlt
  · have p : 2^k ≤ 2^v := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_eq_false_of_lt (hi.trans_le p),Nat.testBit_eq_false_of_lt (hj.trans_le p)]

private theorem low_stays (k v i z : ℕ) (hv : v<k) :
    (i+2^k*z) % 2^v=i % 2^v ∧ dig (i+2^k*z) v=dig i v := by
  obtain ⟨q,eq⟩ := Nat.pow_dvd_pow 2 (show v+1≤k by omega)
  rw [pow_succ] at eq
  have e : 2^k*z=2^v*(2*q*z) := by rw [eq]; ring
  rw [e]
  constructor
  · rw [Nat.add_mod]
    simp
  · unfold dig
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.add_mod]
    have h : (2*q*z) % 2=0 := by
      rw [show 2*q*z=(q*z)*2 by ring, Nat.mul_mod,show 2%2=0 by decide]
      simp
    rw [h]
    simp

private theorem pick (N : Node) (r : ℕ) (A : Word) (k : ℕ) :
    ∃ i < 2^k, ∀ v < k, sign i v=(A (N v (i % 2^v)) != A r) := by
  induction k with
  | zero => exact ⟨0,by decide,fun v hv => (Nat.not_lt_zero _ hv).elim⟩
  | succ k ih =>
    obtain ⟨i,hi,h⟩ := ih
    let b := A (N k i) != A r
    let j := i+2^k*b.toNat
    have ht : b.toNat<2 := by cases b <;> decide
    have e : b.toNat=0 ∨ b.toNat=1 := by omega
    have pos : 0 < (2:ℕ)^k := by positivity
    have bound : j < 2^(k+1) := by unfold j; rw [pow_succ]; rcases e with e|e <;> rw [e] <;> omega
    refine ⟨j,bound,fun v hv => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with ev|hv'
    · subst v
      have er : j % 2^k=i := by unfold j; rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt hi]
      have pr : j/2^k=b.toNat := by unfold j; rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hi,zero_add]
      rw [er]
      change (j / 2^k % 2 == 1)=b
      rw [pr,Nat.mod_eq_of_lt ht]
      cases b <;> rfl
    · have e := (low_stays k v i b.toNat hv').1
      change sign j v=(A (N v (j % 2^v)) != A r)
      change j % 2^v=i % 2^v at e
      have hs : sign j v=sign i v := congrArg (fun x : ℕ => x == 1) (low_stays k v i b.toNat hv').2
      rw [hs,e,h v hv']

private theorem same_bne : ∀ x y : Bool, (x != (x != y))=y := by decide +kernel

private theorem not_good (k : ℕ) (N : Node) (r : ℕ) : fails (form k N r) := by
  rintro ⟨A,hA⟩
  obtain ⟨i,hi,found⟩ := pick N r A k
  have fixed (v : ℕ) (hv : v<k+1) : value A (code k N r i v)=A r := by
    rw [code_value]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with ev|h
    · subst v
      simp [top_zero k i hi,var]
    · rw [var,if_neg h.ne,found v h,same_bne]
  obtain ⟨p,hp,q,hq,w⟩ := hA i (by rw [form_len]; exact hi)
  rw [row_len _ _ _ _ hi] at hp hq
  rw [read_code _ _ _ _ _ hi hp,read_code _ _ _ _ _ hi hq,fixed p hp,fixed q hq] at w
  exact w rfl

private theorem bare_var (k i v : ℕ) : var k (fun v _ => v) k i v=v := by unfold var; split <;> simp_all

private theorem bare_min (k : ℕ) : minimal (bare k) := by
  intro i hi
  change i<(form k (fun v _ => v) k).length at hi
  rw [form_len] at hi
  refine ⟨sign i,fun j hj ne => ?_⟩
  change j<(form k (fun v _ => v) k).length at hj
  rw [form_len] at hj
  change nsat (form k (fun v _ => v) k) (sign i) j
  obtain ⟨v,hv,he⟩ := bit_difference hi hj ne.symm
  refine ⟨v,by rw [row_len _ _ _ _ hj]; omega,k,by rw [row_len _ _ _ _ hj]; omega,?_⟩
  rw [read_code _ _ _ _ _ hj (by omega),read_code _ _ _ _ _ hj (by omega),code_value,code_value,
    bare_var,bare_var,top_zero k i hi,top_zero k j hj]
  have tt : ∀ x y : Bool, x≠y → (x != y)≠(false != false) := by decide +kernel
  exact tt _ _ he

private def pull (f : ℕ → ℕ) (A : Word) := fun v => value A (f v)

private theorem pull_value (f : ℕ → ℕ) (A : Word) (l : ℕ) :
    value (pull f A) l=value A (image f l) := by
  let k := f (l/2)
  have par : ((k % 2+l % 2) % 2 == 1)=((k % 2 == 1) != (l % 2 == 1)) := by
    have a : k % 2=0 ∨ k % 2=1 := by omega
    have b : l % 2=0 ∨ l % 2=1 := by omega
    rcases a with a|a <;> rcases b with b|b <;> simp [a,b]
  have div : image f l/2=k/2 := by change (2*(k/2)+(k % 2+l % 2) % 2)/2=_; omega
  have mod : image f l % 2=(k % 2+l % 2) % 2 := by
    change (2*(k/2)+(k % 2+l % 2) % 2) % 2=_; omega
  have x : ∀ a b c : Bool, ((a != b) != c)=(a != (b != c)) := by decide +kernel
  unfold value
  rw [div,mod,par]
  exact x _ _ _

private theorem pull_clause {C F : Formula} {f : ℕ → ℕ} {A : Word} {c d : ℕ}
    (h : (C.getD c []).map (image f)=F.getD d []) (sat : nsat F A d) :
    nsat C (pull f A) c := by
  have length : (C.getD c []).length=(F.getD d []).length := by
    simpa using congrArg List.length h
  obtain ⟨p,hp,q,hq,e⟩ := sat
  rw [←length] at hp hq
  have mapped (j : ℕ) (hj : j < (C.getD c []).length) :
      (F.getD d []).getD j 0=image f ((C.getD c []).getD j 0) := by
    rw [←h,List.getD_eq_getElem _ _ (by simpa using hj),List.getD_eq_getElem _ _ hj,List.getElem_map]
  rw [mapped p hp,mapped q hq,←pull_value,←pull_value] at e
  exact ⟨p,hp,q,hq,e⟩

private theorem cover_bound {C F : Formula} {f : ℕ → ℕ}
    (hc : fails C) (mi : minimal F) (mp : maps C F f) : F.length≤C.length := by
  classical
  have choice (i : Fin C.length) : ∃ j : Fin F.length, (C.getD i.val []).map (image f)=F.getD j.val [] := by
    obtain ⟨j,hj,h⟩ := mp i.val i.isLt
    exact ⟨⟨j,hj⟩,h⟩
  choose q hq using choice
  have sur : Function.Surjective q := by
    intro j
    by_contra e
    obtain ⟨A,hA⟩ := mi j.val j.isLt
    apply hc
    refine ⟨pull f A,fun c hc₀ => ?_⟩
    let i : Fin C.length := ⟨c,hc₀⟩
    exact pull_clause (hq i) (hA (q i).val (q i).isLt (fun k => e ⟨i,Fin.ext k⟩))
  simpa using Fintype.card_le_of_surjective q sur

private def tree (v i : ℕ) := 2^v+i
private def wide (k : ℕ) : Formula := form k tree 0

private theorem pow_order {a b : ℕ} (h : a≤b) : (2:ℕ)^a≤2^b := Nat.pow_le_pow_right (by omega) h

private theorem tree_gap (v i : ℕ) (hi : i < 2^v) : 2^v≤tree v i ∧ tree v i<2^(v+1) := by
  unfold tree
  rw [pow_succ]
  omega

private theorem level_exists (k x : ℕ) (pos : 0<x) (hx : x<2^k) :
    ∃ v<k, (2:ℕ)^v≤x ∧ x<2^(v+1) := by
  induction k with
  | zero => simp at hx; omega
  | succ k ih =>
    by_cases h : x < 2^k
    · obtain ⟨v,hv,p,q⟩ := ih h
      exact ⟨v,by omega,p,q⟩
    · exact ⟨k,by omega,by omega,hx⟩

private theorem level_unique (x a b : ℕ) (h₁ : 2^a≤x) (h₂ : x<2^(a+1)) (h₃ : 2^b≤x) (h₄ : x<2^(b+1)) :
    a=b := by
  rcases lt_trichotomy a b with h|rfl|h
  · have e := pow_order (show a+1≤b by omega)
    omega
  · rfl
  · have e := pow_order (show b+1≤a by omega)
    omega

private noncomputable def project (k x : ℕ) : ℕ := by
  classical
  exact if h : ∃ v<k, (2:ℕ)^v≤x ∧ x<2^(v+1) then 2*h.choose else 2*k

private theorem proj_zero (k : ℕ) : project k 0=2*k := by
  classical
  have e : ¬∃ v<k, (2:ℕ)^v≤0 ∧ 0<2^(v+1) := by
    rintro ⟨v,_,h,_⟩
    have e : 0 < (2:ℕ)^v := by positivity
    omega
  simp [project,e]

private theorem proj_tree (k v i : ℕ) (h : v<k) (hi : i<2^v) :
    project k (tree v i)=2*v := by
  classical
  have g := tree_gap v i hi
  have e : ∃ j<k, (2:ℕ)^j≤tree v i ∧ tree v i<2^(j+1) := ⟨v,h,g⟩
  unfold project
  rw [dite_eq_left e]
  rw [level_unique _ _ _ e.choose_spec.2.1 e.choose_spec.2.2 g.1 g.2]

private theorem tree_map (k i : ℕ) (hi : i<2^k) :
    ((wide k).getD i []).map (image (project k))=(bare k).getD i [] := by
  rw [wide,bare,form_row _ _ _ _ hi,form_row _ _ _ _ hi,List.map_map]
  apply List.map_congr_left
  intro v hv
  have hv := List.mem_range.mp hv
  have scale : project k (var k tree 0 i v)=2*v := by
    unfold var
    by_cases h : v=k
    · rw [if_pos h,proj_zero,h]
    · rw [if_neg h]
      exact proj_tree k v _ (by omega) (Nat.mod_lt _ (by positivity))
  have D₁ := code_bits k tree 0 i v
  change image (project k) (code k tree 0 i v)=code k (fun v _ => v) k i v
  rw [image,D₁.1,D₁.2,scale,code,bare_var]
  unfold dig
  omega

private theorem wide_min (k : ℕ) : minimal (wide k) := by
  intro i hi
  change i < (form k tree 0).length at hi
  rw [form_len] at hi
  obtain ⟨A,hA⟩ := bare_min k i (by simpa [bare,form_len] using hi)
  refine ⟨pull (project k) A,fun d hd hne => ?_⟩
  change d < (form k tree 0).length at hd
  rw [form_len] at hd
  exact pull_clause (tree_map k d hd) (hA d (by simpa [bare,form_len] using hd) hne)

private theorem wide_square (k : ℕ) : square (wide k) := by
  constructor
  · intro i hi v hv
    have hi : i < 2^k := by simpa [wide,form_len] using hi
    change v < ((form k tree 0).getD i []).length at hv
    rw [row_len _ _ _ _ hi] at hv
    rw [wide,read_code _ _ _ _ _ hi hv,(code_bits ..).1,form_len]
    unfold var
    by_cases h : v=k
    · rw [if_pos h]
      positivity
    · rw [if_neg h]
      exact (tree_gap v _ (Nat.mod_lt _ (by positivity))).2.trans_le (pow_order (by omega))
  · intro x hx
    have hx : x < 2^k := by simpa [wide,form_len] using hx
    by_cases h : x=0
    · subst x
      have h₀ : 0 < (2:ℕ)^k := by positivity
      refine ⟨0,by simpa [wide,form_len] using h₀,k,by rw [wide,row_len _ _ _ _ h₀]; omega,?_⟩
      rw [wide,read_code _ _ _ _ _ h₀ (by omega),(code_bits ..).1,var,if_pos rfl]
    · obtain ⟨v,hv,hl,hu⟩ := level_exists k x (by omega) hx
      let i := x-2^v
      have H : i < 2^v := by unfold i; rw [pow_succ] at hu; omega
      have Li : i < 2^k := H.trans_le (pow_order hv.le)
      refine ⟨i,by simpa [wide,form_len] using Li,v,by rw [wide,row_len _ _ _ _ Li]; omega,?_⟩
      rw [wide,read_code _ _ _ _ _ Li (by omega),(code_bits ..).1,var,if_neg hv.ne,Nat.mod_eq_of_lt H]
      unfold tree i
      omega

private theorem wide_maps (k : ℕ) : maps (wide k) (bare k) (project k) := by
  intro i hi
  have hi : i<2^k := by simpa [wide,form_len] using hi
  exact ⟨i,by simpa [bare,form_len] using hi,tree_map k i hi⟩

private theorem bare_expected (k : ℕ) : bare k =
    (List.range (2^k)).map (fun i => (List.range (k+1)).map (fun v => 2*v+(i/2^v) % 2)) := by
  unfold bare form
  apply List.map_congr_left
  intro i _
  apply List.map_congr_left
  intro v _
  simp only [code,bare_var,dig]

private theorem result (k : ℕ) :
    fails (bare k) ∧ minimal (bare k) ∧
    (∀ C f, fails C → maps C (bare k) f → 2^k≤C.length) ∧
    ∃ C f, (square C ∧ fails C ∧ minimal C ∧ maps C (bare k) f) ∧ C.length=2^k := by
  refine ⟨not_good k (fun v _ => v) k,bare_min k,?_,wide k,project k,
    ⟨wide_square k,not_good k tree 0,wide_min k,wide_maps k⟩,form_len k tree 0⟩
  intro C f h₁ h₂
  simpa [bare,form_len] using cover_bound h₁ (bare_min k) h₂

end PEqualNP.Outside.L_lib_25828_aux

theorem PEqualNP.Outside.L_lib_25828 :
    ∀ (n : ℕ), 0 < n →
  let Cl : List (List ℕ) := (List.range (2 ^ (n - 1))).map (fun i => (List.range n).map (fun v => 2 * v + (i / 2 ^ v) % 2))
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  (bad Cl ∧ minl Cl ∧
   (∀ (Cp : List (List ℕ)) (f : ℕ → ℕ), bad Cp → onto Cp Cl f → 2 ^ (n - 1) ≤ Cp.length) ∧
   (∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length = 2 ^ (n - 1))) := by
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    have h := PEqualNP.Outside.L_lib_25828_aux.result k
    rw [PEqualNP.Outside.L_lib_25828_aux.bare_expected] at h
    exact h

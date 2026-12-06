import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2216_aux
noncomputable section
namespace Heights
abbrev Row (D : Nat) := Fin (D+1) → Fin 3
abbrev Signs (D : Nat) := Fin D → Bool

def valid {D : Nat} (a : Row D) := ∀ j : Fin D, a j.castSucc ≠ a j.succ

def fits (h : Nat) {D : Nat} (w : Row D × Row D) :=
  ∃ f : Fin (h+1) → Row D,
    f 0 = w.1 ∧ f (Fin.last h) = w.2 ∧ (∀ i, valid (f i)) ∧
    ∀ (i : Fin h) (j : Fin (D+1)), f i.castSucc j ≠ f i.succ j

noncomputable def dir (a b : Fin 3) : Bool :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  decide ((a.val+1)%3=b.val)

noncomputable def up {D : Nat} (w : Row D) (j : Fin D) :=
  dir (w j.castSucc) (w j.succ)

theorem dir_true (a b : Fin 3) : dir a b = true ↔ (a.val+1)%3=b.val := by simp [dir]

def sign (b : Bool) : Int := if b then 1 else -1

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]

theorem edge_congr (a b : Fin 3) (h : a ≠ b) :
    ((a.val : Int) + sign (dir a b)) % 3 = b.val := by
  have ha := a.isLt
  have hb := b.isLt
  have hab : a.val ≠ b.val := fun he => h (Fin.ext he)
  cases e : dir a b
  · have hn : ¬ (a.val+1)%3=b.val := fun hyp => by
      have hh := (dir_true a b).mpr hyp
      rw [e] at hh
      contradiction
    simp only [sign,e,Bool.false_eq_true,ite_false]
    omega
  · have he := (dir_true a b).mp e
    simp only [sign,e,ite_true]
    omega

def residue (x : Int) : Fin 3 := ⟨(x%3).toNat,by
  have hp := Int.emod_nonneg x (by decide : (3 : Int) ≠ 0)
  have hq := Int.emod_lt_of_pos x (by decide : (0 : Int) < 3)
  omega⟩

theorem residue_val (x : Int) : ((residue x).val : Int) = x%3 :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))

theorem residue_eq {x y : Int} : residue x = residue y ↔ x%3=y%3 := by
  rw [Fin.ext_iff,← residue_val x,← residue_val y,Int.ofNat_inj]

theorem residue_of_fin (c : Fin 3) : residue (c.val : Int) = c := by
  apply Fin.ext
  have h := residue_val (c.val : Int)
  have hp := c.isLt
  omega

theorem step_decode (x : Int) (s : Bool) :
    residue x ≠ residue (x+sign s) ∧ dir (residue x) (residue (x+sign s)) = s := by
  have h₁ := residue_val x
  have h₂ := residue_val (x+sign s)
  constructor
  · intro h
    have he := residue_eq.mp h
    rcases sign_cases s with hh|hh <;> rw [hh] at he <;> omega
  · have he : dir (residue x) (residue (x+sign s))=true ↔ s=true := by
      rw [dir_true]
      cases s <;> simp [sign] at * <;> omega
    cases hp : dir (residue x) (residue (x+sign s)) <;> cases s <;> simp_all

def before (D k : Nat) : Finset (Fin D) := Finset.univ.filter (fun j => j.val < k)

theorem prefix_mem {D k : Nat} (i : Fin D) : i ∈ before D k ↔ i.val < k := by simp [before]

theorem prefix_next {D : Nat} (i : Fin D) :
    before D (i.val+1) = insert i (before D i.val) := by
  ext j
  simp only [prefix_mem,Finset.mem_insert,Fin.ext_iff]
  omega

theorem prefix_mono {D k l : Nat} (h : k ≤ l) : before D k ⊆ before D l :=
  fun j hj => (prefix_mem j).mpr ((prefix_mem j).mp hj |>.trans_le h)

def run {D : Nat} (s : Signs D) (k : Nat) : Int :=
  ∑ i ∈ before D k, sign (s i)

theorem run_next {D : Nat} (s : Signs D) (i : Fin D) :
    run s (i.val+1)=run s i.val+sign (s i) := by
  unfold run
  rw [prefix_next,Finset.sum_insert (by simp [prefix_mem]),add_comm]

theorem run_zero {D : Nat} (s : Signs D) : run s 0=0 := by simp [run,before]

theorem run_limits {D : Nat} (s : Signs D) (k : Nat) (hk : k ≤ D) :
    -(k : Int) ≤ run s k ∧ run s k ≤ k ∧ (run s k - k)%2=0 := by
  induction k with
  | zero => simp [run_zero]
  | succ k ih =>
    let i : Fin D := ⟨k,by omega⟩
    have h := run_next s i
    have hh := ih (by omega)
    change run s (k+1) = run s k + sign (s i) at h
    rcases sign_cases (s i) with hs|hs <;> rw [hs] at h <;> omega

theorem row_residue {D : Nat} (w : Row D) (h : valid w) (j : Fin (D+1)) :
    ((w 0).val + run (up w) j.val)%3 = (w j).val := by
  obtain ⟨k,hk⟩ := j
  induction k with
  | zero =>
    change ((w 0).val + run (up w) 0)%3 = (w 0).val
    have hv := (w 0).isLt
    rw [run_zero]
    omega
  | succ k ih =>
    let i : Fin D := ⟨k,by omega⟩
    have hi := run_next (up w) i
    have hc := edge_congr (w i.castSucc) (w i.succ) (h i)
    have hp := ih (by omega)
    change ((w 0).val + run (up w) k)%3 = (w i.castSucc).val at hp
    change ((w 0).val + run (up w) (k+1))%3 = (w i.succ).val
    change run (up w) (k+1) = run (up w) k + sign (up w i) at hi
    change ((w i.castSucc).val + sign (up w i))%3=(w i.succ).val at hc
    rw [hi]
    omega

noncomputable def encode {D : Nat} (s : Signs D) (a : Fin 3) : Row D :=
  fun j => residue ((a.val : Int)+run s j.val)

theorem encode_start {D : Nat} (s : Signs D) (a : Fin 3) : encode s a 0 = a := by
  change residue ((a.val : Int)+run s 0)=a
  rw [run_zero,add_zero,residue_of_fin]

theorem encode_ok {D : Nat} (s : Signs D) (a : Fin 3) : valid (encode s a) ∧ up (encode s a)=s := by
  have step (i : Fin D) :
      encode s a i.castSucc ≠ encode s a i.succ ∧ up (encode s a) i=s i := by
    have he := step_decode ((a.val : Int)+run s i.val) (s i)
    simpa only [encode,up,Fin.val_castSucc,Fin.val_succ,run_next,← add_assoc] using he
  exact ⟨fun i => (step i).1,funext (fun i => (step i).2)⟩

theorem encode_recovers {D : Nat} (w : Row D) (h : valid w) : encode (up w) (w 0)=w := by
  funext j
  apply Fin.ext
  have hv := residue_val ((w 0).val + run (up w) j.val)
  change ((encode (up w) (w 0) j).val : Int) = _ at hv
  rw [row_residue w h j] at hv
  exact Int.ofNat_inj.mp hv

theorem sign_eq_or {x y : Int} (s : Bool) (h : y=x+sign s) : y=x+1 ∨ y=x-1 := by
  rcases sign_cases s with hh|hh
  · exact Or.inl (h.trans (congrArg (x+·) hh))
  · exact Or.inr (by rw [h,hh]; omega)

theorem max_step {a b c d : Int} (ha : c=a+1 ∨ c=a-1) (hb : d=b+1 ∨ d=b-1)
    (hp : (a-b)%2=0) : residue (max a b) ≠ residue (max c d) := by
  intro he
  have hh := residue_eq.mp he
  rcases le_total a b with h|h <;> rcases le_total c d with k|k
  · rw [max_eq_right h,max_eq_right k] at hh
    omega
  · rw [max_eq_right h,max_eq_left k] at hh
    omega
  · rw [max_eq_left h,max_eq_right k] at hh
    omega
  · rw [max_eq_left h,max_eq_left k] at hh
    omega

theorem fits_heights {h D : Nat} (w : Row D × Row D) (A B : Fin (D+1) → Int)
    (hA : ∀ j, residue (A j)=w.1 j) (hB : ∀ j, residue (B j)=w.2 j)
    (hBound : ∀ j, -(h : Int) ≤ A j-B j ∧ A j-B j ≤ h ∧ (A j-B j+h)%2=0)
    (hStepA : ∀ i : Fin D, A i.succ=A i.castSucc+1 ∨ A i.succ=A i.castSucc-1)
    (hStepB : ∀ i : Fin D, B i.succ=B i.castSucc+1 ∨ B i.succ=B i.castSucc-1) :
    fits h w := by
  let F (i : Fin (h+1)) (j : Fin (D+1)) :=
    residue (max (A j-i.val) (B j-(h-(i.val : Int))))
  refine ⟨F,?_,?_,?_,?_⟩
  · funext j
    have hh := (hBound j).1
    change residue (max (A j-(0 : Int)) (B j-(h-(0 : Int)))) = w.1 j
    rw [max_eq_left (by omega),sub_zero,hA]
  · funext j
    have hh := (hBound j).2.1
    change residue (max (A j-(h : Int)) (B j-(h-(h : Int)))) = w.2 j
    rw [max_eq_right (by omega),sub_self,sub_zero,hB]
  · intro i j
    apply max_step
    · have hh := hStepA j
      omega
    · have hh := hStepB j
      omega
    · have hh := (hBound j.castSucc).2.2
      omega
  · intro i j
    apply max_step
    · right
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_succ]
      omega
    · left
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_succ]
      omega
    · have hh := (hBound j).2.2
      simp only [Fin.val_castSucc]
      omega

theorem square_eq (a b c d : Fin 3) (hab : a≠b) (hbd : b≠d) (hac : a≠c) (hcd : c≠d) :
    sign (dir a b)+sign (dir b d)=sign (dir a c)+sign (dir c d) := by
  have h₁ := edge_congr a b hab
  have h₂ := edge_congr b d hbd
  have h₃ := edge_congr a c hac
  have h₄ := edge_congr c d hcd
  rcases sign_cases (dir a b) with ha|ha <;> rcases sign_cases (dir b d) with hb|hb <;>
    rcases sign_cases (dir a c) with hc|hc <;> rcases sign_cases (dir c d) with hd|hd <;> omega

theorem vertical_run {h D : Nat} {w : Row D × Row D} (hw : fits h w) :
    ∃ v : Fin (D+1) → Int,
      (∀ j, -(h : Int) ≤ v j ∧ v j ≤ h ∧ (v j-h)%2=0) ∧
      ((w.1 0).val + v 0)%3=(w.2 0).val ∧
      ∀ j, v j-v 0=run (up w.2) j.val - run (up w.1) j.val := by
  obtain ⟨f,hA,hB,hF,hV⟩ := hw
  let col (j : Fin (D+1)) : Row h := fun i => f i j
  let v (j : Fin (D+1)) := run (up (col j)) h
  have hd (j : Fin D) : v j.succ-v j.castSucc=sign (up w.2 j)-sign (up w.1 j) := by
    have hi (k : Nat) (hk : k ≤ h) :
        run (up (col j.succ)) k - run (up (col j.castSucc)) k =
          sign (up (f ⟨k,by omega⟩) j) - sign (up (f 0) j) := by
      induction k with
      | zero => simp [run_zero]
      | succ k ih =>
        let i : Fin h := ⟨k,by omega⟩
        have hSq := square_eq (f i.castSucc j.castSucc) (f i.castSucc j.succ)
          (f i.succ j.castSucc) (f i.succ j.succ) (hF _ j) (hV i _) (hV i _) (hF _ j)
        change sign (up (f i.castSucc) j)+sign (up (col j.succ) i)=
          sign (up (col j.castSucc) i)+sign (up (f i.succ) j) at hSq
        have h₁ := run_next (up (col j.succ)) i
        have h₂ := run_next (up (col j.castSucc)) i
        have hh := ih (by omega)
        change run (up (col j.succ)) k-run (up (col j.castSucc)) k=
          sign (up (f i.castSucc) j)-sign (up (f 0) j) at hh
        change run (up (col j.succ)) (k+1)-run (up (col j.castSucc)) (k+1)=
          sign (up (f i.succ) j)-sign (up (f 0) j)
        change run (up (col j.succ)) (k+1)=run (up (col j.succ)) k+sign (up (col j.succ) i) at h₁
        change run (up (col j.castSucc)) (k+1)=run (up (col j.castSucc)) k+sign (up (col j.castSucc) i) at h₂
        omega
    exact (hi h le_rfl).trans (by rw [show (⟨h,by omega⟩ : Fin (h+1))=Fin.last h from rfl,hA,hB])
  refine ⟨v,fun j => run_limits _ _ le_rfl,?_,?_⟩
  · have hh := row_residue (col 0) (fun i => hV i 0) (Fin.last h)
    change ((f 0 0).val + v 0)%3 = (f (Fin.last h) 0).val at hh
    rwa [hA,hB] at hh
  · rintro ⟨k,hk⟩
    induction k with
    | zero => change v 0-v 0 = _; simp [run_zero]
    | succ k ih =>
      let j : Fin D := ⟨k,by omega⟩
      have h₁ := run_next (up w.1) j
      have h₂ := run_next (up w.2) j
      have h₃ := hd j
      have hh := ih (by omega)
      change v j.castSucc - v 0=run (up w.2) k-run (up w.1) k at hh
      change v j.succ - v 0 = run (up w.2) (k+1) - run (up w.1) (k+1)
      change run (up w.1) (k+1)=run (up w.1) k+sign (up w.1 j) at h₁
      change run (up w.2) (k+1)=run (up w.2) k+sign (up w.2 j) at h₂
      omega

noncomputable def defect_set {D : Nat} (w : Row D × Row D) (s : Bool) : Finset (Fin D) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun j => up w.1 j ≠ s ∨ up w.2 j ≠ Bool.not s)

noncomputable def good_set {D : Nat} (w : Row D × Row D) (s : Bool) : Finset (Fin D) :=
  (defect_set w s)ᶜ

theorem mem_defect {D : Nat} (w : Row D × Row D) (s : Bool) (j : Fin D) :
    j ∈ defect_set w s ↔ up w.1 j ≠ s ∨ up w.2 j ≠ Bool.not s := by simp [defect_set]

theorem mem_good {D : Nat} (w : Row D × Row D) (s : Bool) (j : Fin D) :
    j ∈ good_set w s ↔ up w.1 j=s ∧ up w.2 j=Bool.not s := by
  simp only [good_set,Finset.mem_compl,mem_defect,not_or,ne_eq,Classical.not_not]

theorem card_good {D : Nat} (w : Row D × Row D) (s : Bool) :
    (defect_set w s).card+(good_set w s).card=D := by
  have h := Finset.card_le_univ (defect_set w s)
  rw [good_set,Finset.card_compl,Fintype.card_fin]
  rw [Fintype.card_fin] at h
  omega

noncomputable def distance {D : Nat} (w : Row D × Row D) :=
  min (defect_set w false).card (defect_set w true).card

noncomputable def rejected (h D : Nat) : Finset (Row D × Row D) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun w => valid w.1 ∧ valid w.2 ∧ ¬fits h w)

theorem mem_rejected {h D : Nat} (w : Row D × Row D) :
    w ∈ rejected h D ↔ valid w.1 ∧ valid w.2 ∧ ¬fits h w := by simp [rejected]

theorem sign_diff (a b : Bool) :
    sign a-sign b=(if a=true ∧ b=false then 2 else 0)-(if a=false ∧ b=true then 2 else 0) := by
  cases a <;> cases b <;> decide

theorem twice_count {α : Type} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    (∑ i ∈ s, if p i then (2 : Int) else 0)=2*(s.filter p).card := by
  rw [Finset.sum_ite]
  simp [nsmul_eq_mul,mul_comm]

theorem run_diff {D : Nat} (w : Row D × Row D) (k : Nat) :
    run (up w.1) k-run (up w.2) k =
      2*(((before D k ∩ good_set w true).card : Int) - (before D k ∩ good_set w false).card) := by
  classical
  let S := before D k
  have hh (b : Bool) : S.filter (fun j => up w.1 j=b ∧ up w.2 j=Bool.not b) =
      S ∩ good_set w b := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_inter,mem_good]
  change (∑ i ∈ S, sign (up w.1 i)) - (∑ i ∈ S, sign (up w.2 i)) = _
  rw [← Finset.sum_sub_distrib]
  simp only [sign_diff,Finset.sum_sub_distrib,twice_count]
  have h₁ := hh true
  have h₂ := hh false
  simp only [Bool.not_true,Bool.not_false] at h₁ h₂
  rw [h₁,h₂]
  ring

theorem spread {D : Nat} (w : Row D × Row D) {t : Nat}
    (hp : (good_set w true).card ≤ t) (hn : (good_set w false).card ≤ t) (u v : Nat) :
    run (up w.1) u-run (up w.2) u - (run (up w.1) v-run (up w.2) v) ≤ 2*(t : Int) := by
  have hMono (b : Bool) {i j : Nat} (h : i ≤ j) :
      (before D i ∩ good_set w b).card ≤ (before D j ∩ good_set w b).card :=
    Finset.card_le_card (fun k hk => by
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hk
      exact Finset.mem_inter.mpr ⟨prefix_mono h h₁,h₂⟩)
  have hBound (b : Bool) (i : Nat) : (before D i ∩ good_set w b).card ≤ (good_set w b).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [run_diff,run_diff]
  rcases le_total u v with h|h
  · have hh := hMono true h
    have ht := hBound false v
    omega
  · have hh := hMono false h
    have ht := hBound true u
    omega

theorem rejection_distance {h D : Nat} (h₀ : 1≤h) (hD : h≤D)
    (w : Row D × Row D) (hw : w∈rejected h D) : distance w ≤ D-h+1 := by
  classical
  obtain ⟨ha,hb,hn⟩ := (mem_rejected w).mp hw
  by_contra! hFail
  have hPos : D-h+1 < (defect_set w true).card := hFail.trans_le (min_le_right _ _)
  have hNeg : D-h+1 < (defect_set w false).card := hFail.trans_le (min_le_left _ _)
  have hTotalP := card_good w true
  have hTotalN := card_good w false
  have hh : 2 ≤ h := by omega
  have hp : (good_set w true).card ≤ h-2 := by omega
  have hm : (good_set w false).card ≤ h-2 := by omega
  let δ (j : Fin (D+1)) := run (up w.1) j.val-run (up w.2) j.val
  let T := (Finset.univ : Finset (Fin (D+1))).image δ
  let hT : T.Nonempty := ⟨δ 0,Finset.mem_image_of_mem δ (Finset.mem_univ _)⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem T hT)
  have hmin (j : Fin (D+1)) : δ i ≤ δ j := hi ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem δ (Finset.mem_univ j))
  have hEven (j : Fin (D+1)) : (δ j)%2=0 := by dsimp [δ]; rw [run_diff]; omega
  let x : Int := (w.1 0).val
  let y : Int := (w.2 0).val
  let t := (2*(x-y+h+δ i))%3
  let c := -(h : Int)-δ i+2*t
  have hC : c%3=(x-y)%3 := by dsimp [c,t]; omega
  have ht : 0 ≤ t ∧ t ≤ 2 := by dsimp [t]; omega
  let A (j : Fin (D+1)) := x+run (up w.1) j.val
  let B (j : Fin (D+1)) := x-c+run (up w.2) j.val
  apply hn
  apply fits_heights w A B
  · intro j
    have hv := row_residue w.1 ha j
    rw [← residue_of_fin (w.1 j)]
    apply residue_eq.mpr
    have hLt := (w.1 j).isLt
    change (x+run (up w.1) j.val)%3=(w.1 j).val at hv
    change (x+run (up w.1) j.val)%3 = ((w.1 j).val : Int)%3
    omega
  · intro j
    have hv := row_residue w.2 hb j
    rw [← residue_of_fin (w.2 j)]
    apply residue_eq.mpr
    have hLt := (w.2 j).isLt
    change (y+run (up w.2) j.val)%3=(w.2 j).val at hv
    change (x-c+run (up w.2) j.val)%3 = ((w.2 j).val : Int)%3
    omega
  · intro j
    have hJ := hmin j
    have hD := spread w hp hm j.val i.val
    change δ j-δ i ≤ 2*((h-2 : Nat) : Int) at hD
    have hi' := hEven i
    have hj' := hEven j
    have hEq : A j-B j = c+δ j := by dsimp [A,B,δ]; ring
    rw [hEq]
    dsimp only [c]
    omega
  · intro j
    apply sign_eq_or (up w.1 j)
    change x+run (up w.1) (j.val+1) = x+run (up w.1) j.val+sign (up w.1 j)
    rw [run_next,add_assoc]
  · intro j
    apply sign_eq_or (up w.2 j)
    change x-c+run (up w.2) (j.val+1) = x-c+run (up w.2) j.val+sign (up w.2 j)
    rw [run_next,add_assoc]

end Heights
namespace Tape
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

structure Source (X : Type) where
  width : Nat
  input : X → List Bool
  length_eq : ∀ x, (input x).length=width

def feed (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

def exec (G : List Gate) (w : List Bool) : List Bool := (Circuit.mk G 0).wires w

theorem exec_cons (g : Gate) (G : List Gate) (w : List Bool) :
    exec (g::G) w = exec G (feed w g) := rfl

theorem exec_app (G H : List Gate) (w : List Bool) : exec (G++H) w=exec H (exec G w) := by
  simp [exec,Circuit.wires,List.foldl_append]

theorem exec_len (G : List Gate) (w : List Bool) : (exec G w).length=w.length+G.length := by
  induction G generalizing w with
  | nil => simp [exec,Circuit.wires]
  | cons a G ih => rw [exec_cons,ih]; simp [feed]; omega

theorem exec_keep (G : List Gate) (w : List Bool) (i : Nat) (hi : i<w.length) :
    (exec G w).getD i false=w.getD i false := by
  induction G generalizing w with
  | nil => rfl
  | cons a G ih =>
    rw [exec_cons,ih _ (by simp [feed]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem exec_new (G : List Gate) (w : List Bool) (g : Gate) :
    (exec (G++[g]) w).getD (w.length+G.length) false =
      g.op.eval (g.inputs.map (fun i => (exec G w).getD i false)) := by
  rw [exec_app,← exec_len]
  simp [exec,Circuit.wires]

def Good (n : Nat) (G : List Gate) : Prop :=
  FanInTwo ⟨G,0⟩ ∧ ReadsBack n ⟨G,0⟩

theorem good_nil (n : Nat) : Good n [] := by simp [Good,FanInTwo,ReadsBack]

theorem good_push {n : Nat} {G : List Gate} (hG : Good n G) (g : Gate)
    (ho : g.op=.and ∨ g.op=.or ∨ g.op=.not) (hh : g.inputs.length≤2)
    (hR : ∀ i∈g.inputs, i<n+G.length) : Good n (G++[g]) := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with he|he
    · exact hG.1 a he
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨by simpa using ho,hh⟩
  · intro j hj i hi
    change i∈((G++[g]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases hz : j<G.length
    · rw [List.getD_append _ _ _ _ hz] at hi
      exact hG.2 j hz i hi
    · change j<(G++[g]).length at hj
      have he : j=G.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      simp at hi
      exact hR i hi

def Has {X : Type} (S : Source X) (G : List Gate) (f : X → Bool) : Prop :=
  ∃ u < S.width+G.length, ∀ x, (exec G (S.input x)).getD u false=f x

theorem has_congr {X : Type} {S : Source X} {G : List Gate} {f g : X → Bool}
    (h : Has S G f) (e : ∀ i, f i=g i) : Has S G g := (funext e) ▸ h

theorem has_keep {X : Type} {S : Source X} {G H : List Gate} {f : X → Bool}
    (hp : G <+: H) (hf : Has S G f) : Has S H f := by
  obtain ⟨R,rfl⟩ := hp
  obtain ⟨i,hi,he⟩ := hf
  refine ⟨i,by simp only [List.length_append]; omega,fun x => ?_⟩
  rw [exec_app,exec_keep R _ _ (by simpa only [exec_len,S.length_eq] using hi),he]

structure Grow (n : Nat) (G H : List Gate) (a : Nat) : Prop where
  chain : G <+: H
  good : Good n H
  size : H.length≤G.length+a

theorem grow_id {n : Nat} {G : List Gate} (h : Good n G) : Grow n G G 0 :=
  ⟨List.prefix_rfl,h,by simp⟩

theorem grow_le {n : Nat} {G H : List Gate} {a b : Nat} (h : Grow n G H a) (hle : a≤b) : Grow n G H b :=
  ⟨h.chain,h.good,h.size.trans (Nat.add_le_add_left hle _)⟩

theorem grow_chain {n : Nat} {G H J : List Gate} {a b : Nat}
    (h : Grow n G H a) (h' : Grow n H J b) : Grow n G J (a+b) :=
  ⟨h.chain.trans h'.chain,h'.good,by have := h.size; have := h'.size; omega⟩

theorem map_has {X : Type} (S : Source X) (G : List Gate) (Q : List (X→Bool))
    (h : ∀ f∈Q, Has S G f) :
    ∃ T : List Nat, T.length=Q.length ∧ (∀ i∈T, i<S.width+G.length) ∧
      ∀ x, T.map (fun i => (exec G (S.input x)).getD i false) = Q.map (fun f => f x) := by
  induction Q with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons f Q ih =>
    obtain ⟨i,hi,he⟩ := h f List.mem_cons_self
    obtain ⟨T,hT,hR,hX⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    refine ⟨i::T,by simp [hT],?_,fun x => by simp only [List.map_cons,he x,hX x]⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hh
    · exact hi
    · exact hR j hh

theorem add_op {X : Type} {S : Source X} {G : List Gate} (hG : Good S.width G)
    (p : GateOp) (hp : p=.and ∨ p=.or ∨ p=.not) (L : List (X→Bool)) (hl : L.length≤2)
    (hf : ∀ f∈L, Has S G f) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun x => p.eval (L.map (fun f => f x))) := by
  obtain ⟨T,hlen,hT,he⟩ := map_has S G L hf
  let g : Gate := ⟨p,T⟩
  refine ⟨G++[g],⟨⟨[g],rfl⟩,good_push hG g hp (by simpa [g,hlen] using hl) hT,by simp⟩,
    S.width+G.length,by simp,fun x => ?_⟩
  have h := exec_new G (S.input x) g
  rw [S.length_eq] at h
  rw [h]
  change p.eval _ = _
  rw [he]

def both (p a b : Bool) : Bool := if p then a && b else a || b

theorem add_bin {X : Type} {S : Source X} {G : List Gate} {f g : X→Bool}
    (hG : Good S.width G) (p : Bool) (hf : Has S G f) (hg : Has S G g) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun x => both p (f x) (g x)) := by
  have hh := add_op hG (if p then .and else .or) (by cases p <;> simp) [f,g] (by simp)
    (by intro u hu; simp at hu; rcases hu with rfl|rfl <;> assumption)
  cases p <;> simpa [both,GateOp.eval] using hh

theorem add_not {X : Type} {S : Source X} {G : List Gate} {f : X→Bool}
    (hG : Good S.width G) (hf : Has S G f) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun x => !(f x)) := by
  simpa [GateOp.eval] using add_op hG .not (Or.inr (Or.inr rfl)) [f] (by simp)
    (by intro u hu; obtain rfl := List.mem_singleton.mp hu; exact hf)

theorem add_const {X : Type} {S : Source X} {G : List Gate} (hG : Good S.width G) (b : Bool) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun _ => b) := by
  have hh := add_op hG (if b then .and else .or) (by cases b <;> simp) [] (by simp) (by simp)
  cases b <;> simpa [GateOp.eval] using hh

def HasVec {X : Type} (S : Source X) (G : List Gate) (V : List (X→Bool)) : Prop :=
  ∀ f∈V, Has S G f

def Mono (n : Nat) (G : List Gate) : Prop := Good n G ∧ Monotone2 ⟨G,0⟩

theorem mono_nil (n : Nat) : Mono n [] := ⟨good_nil n,by simp [Monotone2]⟩

theorem add_mono {X : Type} {S : Source X} {G : List Gate} (hG : Mono S.width G) (p : GateOp)
    (hp : p=.and ∨ p=.or) (L : List (X→Bool)) (hL : L.length≤2) (h : HasVec S G L) :
    ∃ H, Grow S.width G H 1 ∧ Mono S.width H ∧ Has S H (fun x => p.eval (L.map (fun f => f x))) := by
  obtain ⟨T,hlen,hT,he⟩ := map_has S G L h
  let g : Gate := ⟨p,T⟩
  have hG' := good_push hG.1 g (by tauto) (by simpa [g,hlen] using hL) hT
  refine ⟨G++[g],⟨⟨[g],rfl⟩,hG',by simp⟩,⟨hG',?_⟩,S.width+G.length,by simp,fun x => ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hG.2 a h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by simpa [g] using hp,by simpa [g,hlen] using hL⟩
  · have hp := exec_new G (S.input x) g
    rw [S.length_eq] at hp
    rw [hp]
    change p.eval _ = _
    rw [he]

end Tape
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Tape Finset
open scoped Classical

abbrev PairColor := Fin 3 × Fin 3
abbrev Signs := Bool × Bool

def listing (α : Type) [Fintype α] := (Finset.univ : Finset α).toList

theorem listing_mem {α : Type} [Fintype α] (a : α) : a∈listing α := by simp [listing]
theorem listing_len (α : Type) [Fintype α] : (listing α).length=Fintype.card α := by simp [listing]

theorem sumToList {α : Type} (S : Finset α) (f : α → Nat) : (S.toList.map f).sum=∑ a∈S,f a := by
  rw [←Multiset.sum_coe,←Multiset.map_coe,Finset.coe_toList]
  rfl

theorem listNatSum {α : Type} (L : List α) (f : α → Nat) (c : Nat) (h : ∀ a∈L,f a ≤ c) :
    (L.map f).sum ≤ L.length*c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have hL := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,one_mul]
    omega

structure Lang (α : Type) where
  start : α  →  Prop
  stop : α  →  Prop
  next : Nat  →  α  →  Signs  →  Option α
  colorAt : Nat  →  α  →  PairColor

namespace Lang

variable {α : Type} [Fintype α] (P : Lang α)

def edge (j : Nat) (a b : α) := ∃ d, P.next j a d = some b
def outs (j : Nat) (a : α) := (listing Signs).filterMap (P.next j a)
def ins (j : Nat) (b : α) := (listing α).filter (fun a => decide (P.edge j a b))

theorem out_edge (j : Nat) (a b : α) : b∈P.outs j a ↔ P.edge j a b := by
  unfold outs edge
  simp only [List.mem_filterMap,listing_mem,true_and]

theorem in_edge (j : Nat) (a b : α) : a∈P.ins j b ↔ P.edge j a b := by
  unfold ins
  simp only [List.mem_filter,listing_mem,true_and,decide_eq_true_eq]

theorem out_count (j : Nat) (a : α) : (P.outs j a).length ≤ 4 := by
  unfold outs
  have h := List.length_filterMap_le (P.next j a) (listing Signs)
  exact h.trans (by simp [listing_len,Fintype.card_prod])

theorem in_sum (j : Nat) : ∑ b : α, (P.ins j b).length  ≤  4*Fintype.card α := by
  have conv (b : α) : (P.ins j b).length=((Finset.univ : Finset α).filter (fun a => P.edge j a b)).card := by
    have e : (P.ins j b).toFinset = (Finset.univ : Finset α).filter (fun a => P.edge j a b) := by
      ext a
      simp [P.in_edge]
    have hn : (P.ins j b).Nodup := (Finset.nodup_toList _).filter _
    rw [←e,List.toFinset_card_of_nodup hn]
  simp_rw [conv,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _  ≤  ∑ a : α,(4:Nat) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [Finset.sum_boole]
      have he : ((Finset.univ : Finset α).filter (fun b => P.edge j a b))=(P.outs j a).toFinset := by
        ext b
        simp [P.out_edge]
      rw [he]
      exact (List.toFinset_card_le _).trans (P.out_count j a)
    _ = _ := by simp [Nat.mul_comm]

variable {X : Type} (lits : Nat  →  PairColor  →  X  →  Bool)

def on (j : Nat) (a : α) := lits j (P.colorAt j a)

def fwd (P : Lang α) (lits : Nat → PairColor → X → Bool) (x : X) : Nat  →  α  →  Bool
  | 0,a => if P.start a then P.on lits 0 a x else false
  | j+1,a => P.on lits (j+1) a x && (P.ins j a).any (fun b => fwd P lits x j b)

def bwd (P : Lang α) (lits : Nat → PairColor → X → Bool) (x : X) (j : Nat) : Nat  →  α  →  Bool
  | 0,a => decide (P.stop a)
  | k+1,a => (P.outs j a).any (fun b => P.on lits (j+1) b x && bwd P lits x (j+1) k b)

def live (D : Nat) (x : X) (j : Nat) (a : α) :=
  P.fwd lits x j a && P.bwd lits x j (D-j) a

def Trail (x : X) (D : Nat) (t : Nat  →  α) : Prop :=
  P.start (t 0) ∧ P.stop (t D) ∧
  (∀ i ≤ D, P.on lits i (t i) x=true) ∧ ∀ i < D,P.edge i (t i) (t (i+1))

theorem fwd_trace (x : X) (j : Nat) (a : α) :
    P.fwd lits x j a=true ↔ ∃ t : Nat → α, t j=a ∧ P.start (t 0) ∧
      (∀ i ≤ j,P.on lits i (t i) x=true) ∧ ∀ i < j,P.edge i (t i) (t (i+1)) := by
  induction j generalizing a with
  | zero =>
    constructor
    · intro e
      by_cases h : P.start a
      · have he : P.on lits 0 a x=true := by simpa [fwd,h] using e
        refine ⟨fun _ => a,rfl,h,?_,by omega⟩
        intro i hi
        have h' : i=0 := by omega
        subst i
        exact he
      · simp [fwd,h] at e
    · rintro ⟨t,e,hs,hl,_⟩
      simp [fwd,←e,hs,hl 0 le_rfl]
  | succ j ih =>
    simp only [fwd,Bool.and_eq_true,List.any_eq_true,P.in_edge,ih]
    constructor
    · rintro ⟨ha,b,hba,t,eq,hs,hl,hedge⟩
      let v (i : Nat) := if i=j+1 then a else t i
      refine ⟨v,by simp [v],by simpa [v] using hs,?_,?_⟩
      · intro i hi
        by_cases e : i=j+1
        · subst i
          simpa [v] using ha
        · exact (show v i=t i by simp [v,e]).symm ▸ hl i (by omega)
      · intro i hi
        by_cases e : i=j
        · subst i
          simpa [v,eq] using hba
        · have e' : i+1≠j+1 := by omega
          have h' : i≠j+1 := by omega
          simpa [v,e',h',e] using hedge i (by omega)
    · rintro ⟨t,eq,hs,hl,hedge⟩
      exact ⟨eq ▸ hl (j+1) (by omega),t j,eq ▸ hedge j (by omega),
        t,rfl,hs,fun i hi => hl i (by omega),fun i hi => hedge i (by omega)⟩

theorem bwd_trace (x : X) (j k : Nat) (a : α) :
    P.bwd lits x j k a=true ↔ ∃ t : Nat → α, t j=a ∧ P.stop (t (j+k)) ∧
      (∀ i,j < i  →  i ≤ j+k  →  P.on lits i (t i) x=true) ∧
      ∀ i,j ≤ i  →  i < j+k  →  P.edge i (t i) (t (i+1)) := by
  induction k generalizing j a with
  | zero =>
    simp only [bwd,decide_eq_true_eq,Nat.add_zero]
    constructor
    · exact fun ha => ⟨fun _ => a,rfl,ha,by omega,by omega⟩
    · rintro ⟨t,e,h,_,_⟩
      exact e ▸ h
  | succ k ih =>
    simp only [bwd,List.any_eq_true,P.out_edge,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨b,he,hl,t,eq,hs,ht,hedge⟩
      let v (i : Nat) := if i=j then a else t i
      have ee : j+(k+1)=j+1+k := by omega
      refine ⟨v,by simp [v],?_,?_,?_⟩
      · rw [ee]
        simpa [v,show j+1+k≠j by omega] using hs
      · intro i h₀ h₁
        by_cases e : i=j+1
        · subst i
          simpa [v,eq] using hl
        · simpa [v,show i≠j by omega] using ht i (by omega) (by omega)
      · intro i h₀ h₁
        by_cases e : i=j
        · subst i
          simpa [v,eq] using he
        · simpa [v,e,show i+1≠j by omega] using hedge i (by omega) (by omega)
    · rintro ⟨t,eq,hs,ht,hedge⟩
      refine ⟨t (j+1),?_,ht (j+1) (by omega) (by omega),t,rfl,?_,?_,?_⟩
      · exact eq ▸ hedge j le_rfl (by omega)
      · rwa [show j+1+k=j+(k+1) by omega]
      · exact fun i h₀ h₁ => ht i (by omega) (by omega)
      · exact fun i h₀ h₁ => hedge i (by omega) (by omega)

theorem live_trace (D : Nat) (x : X) (j : Nat) (hj : j ≤ D) (a : α) :
    P.live lits D x j a=true ↔ ∃ t : Nat → α,P.Trail lits x D t ∧ t j=a := by
  have e : j+(D-j)=D := by omega
  simp only [live,Bool.and_eq_true,P.fwd_trace,P.bwd_trace,e]
  constructor
  · rintro ⟨⟨u,eu,hu,lu,su⟩,⟨v,ev,hv,lv,sv⟩⟩
    let t (i : Nat) := if i ≤ j then u i else v i
    refine ⟨t,⟨by simpa [t] using hu,?_,?_,?_⟩,by simp [t,eu]⟩
    · by_cases h : D=j
      · subst j
        simpa [t,eu,ev] using hv
      · simpa [t,show ¬D ≤ j by omega] using hv
    · intro i hi
      by_cases h : i ≤ j
      · simpa [t,h] using lu i h
      · simpa [t,h] using lv i (by omega) hi
    · intro i hi
      rcases lt_trichotomy i j with h | rfl | h
      · simpa [t,h.le,show i+1 ≤ j by omega] using su i h
      · simpa [t,eu,ev,show ¬i+1 ≤ i by omega] using sv i le_rfl hi
      · simpa [t,show ¬i ≤ j by omega,show ¬i+1 ≤ j by omega] using sv i h.le hi
  · rintro ⟨t,⟨hs,he,hl,ht⟩,eq⟩
    exact ⟨⟨t,eq,hs,fun i hi => hl i (by omega),fun i hi => ht i (by omega)⟩,
      ⟨t,eq,he,fun i _ hi => hl i hi,fun i _ hi => ht i hi⟩⟩

end Lang

theorem positive_bin {X : Type} {S : Source X} {G : List Gate} (p : Bool) (hG : Mono S.width G)
    {f g : X → Bool} (hf : Has S G f) (hg : Has S G g) :
    ∃ H, Grow S.width G H 1 ∧ Mono S.width H ∧ Has S H (fun x => both p (f x) (g x)) := by
  have h := add_mono hG (if p then .and else .or) (by cases p <;> simp) [f,g] (by simp)
    (by intro a ha; simp at ha; rcases ha with rfl|rfl <;> assumption)
  cases p <;> simpa [both,GateOp.eval] using h

theorem or_list {X β : Type} {S : Source X} {G : List Gate} (hG : Mono S.width G)
    (hf : Has S G (fun _ => false)) (L : List β) (f : β → X → Bool)
    (h : ∀ a∈L,Has S G (f a)) :
    ∃ H, Grow S.width G H L.length ∧ Mono S.width H ∧ Has S H (fun x => L.any (fun a => f a x)) := by
  induction L with
  | nil => exact ⟨G,grow_id hG.1,hG,hf⟩
  | cons a L ih =>
    obtain ⟨H,hGrow,hM,ha⟩ := ih (fun a ha => h a (by simp [ha]))
    obtain ⟨J,hJ,hMJ,hj⟩ := positive_bin false hM (has_keep hGrow.chain (h a (by simp))) ha
    exact ⟨J,grow_chain hGrow hJ,hMJ,hj⟩

theorem build_list {X β : Type} {S : Source X} {G : List Gate} (hG : Mono S.width G)
    (L : List β) (f : β → X → Bool) (c : β → Nat)
    (h : ∀ a∈L, ∀ H, G<+:H  →  Mono S.width H  → 
      ∃ J,Grow S.width H J (c a) ∧ Mono S.width J ∧ Has S J (f a)) :
    ∃ H, Grow S.width G H (L.map c).sum ∧ Mono S.width H ∧ ∀ a∈L,Has S H (f a) := by
  induction L with
  | nil => exact ⟨G,grow_id hG.1,hG,by simp⟩
  | cons a L ih =>
    obtain ⟨H,hH,hM,ha⟩ := ih (fun a ha => h a (by simp [ha]))
    obtain ⟨J,hJ,hMJ,hj⟩ := h a (by simp) H hH.chain hM
    refine ⟨J,by simpa [Nat.add_comm] using grow_chain hH hJ,hMJ,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hj
    · exact has_keep hJ.chain (ha i hi)

namespace Lang

variable {α X : Type} [Fintype α] (P : Lang α) (S : Source X) (lit : Nat → PairColor → X → Bool)

theorem build_fwd {G : List Gate} (hG : Mono S.width G) (hz : Has S G (fun _ => false))
    (D : Nat) (hL : ∀ j ≤ D, ∀ c,Has S G (lit j c)) (u : Nat) (hu : u ≤ D) :
    ∃ H, Grow S.width G H (u*(5*Fintype.card α)) ∧ Mono S.width H ∧
      ∀ j ≤ u,∀ a, Has S H (fun x => P.fwd lit x j a) := by
  induction u with
  | zero =>
    refine ⟨G,by simpa using grow_id hG.1,hG,?_⟩
    intro j hj a
    have e : j=0 := by omega
    subst j
    by_cases h : P.start a
    · simpa [fwd,h,on] using hL 0 (Nat.zero_le _) (P.colorAt 0 a)
    · simpa [fwd,h] using hz
  | succ u ih =>
    obtain ⟨H,hH,hM,ha⟩ := ih (by omega)
    have e := build_list hM (listing α) (fun a x => P.fwd lit x (u+1) a)
      (fun a => (P.ins u a).length+1) (by
        intro a _ J hJ hJM
        have pre := hH.chain.trans hJ
        obtain ⟨K,hK,hKM,hk⟩ := or_list hJM (has_keep pre hz) (P.ins u a)
          (fun b x => P.fwd lit x u b) (fun b _ => has_keep hJ (ha _ le_rfl b))
        obtain ⟨R,hR,hRM,hr⟩ := positive_bin true hKM
          (has_keep (pre.trans hK.chain) (hL (u+1) hu (P.colorAt (u+1) a))) hk
        exact ⟨R,grow_chain hK hR,hRM,by simpa [fwd,both,on] using hr⟩)
    obtain ⟨R,hR,hRM,hr⟩ := e
    have hb : ((listing α).map (fun a => (P.ins u a).length+1)).sum  ≤  5*Fintype.card α := by
      rw [listing,sumToList,Finset.sum_add_distrib]
      rw [show (∑ _ : α, (1:Nat))=Fintype.card α by simp]
      have h := P.in_sum u
      omega
    refine ⟨R,?_,hRM,?_⟩
    · simpa [Nat.succ_mul] using grow_chain hH (grow_le hR hb)
    · intro j hj a
      by_cases he : j=u+1
      · exact he.symm ▸ hr a (listing_mem a)
      · exact has_keep hR.chain (ha j (by omega) a)

theorem build_bwd {G : List Gate} (hG : Mono S.width G) (hz : Has S G (fun _ => false))
    (ht : Has S G (fun _ => true))
    (D : Nat) (hL : ∀ j ≤ D, ∀ c,Has S G (lit j c)) (u : Nat) (hu : u ≤ D) :
    ∃ H, Grow S.width G H (u*(5*Fintype.card α)) ∧ Mono S.width H ∧
      ∀ j ≤ D, D-j ≤ u  →  ∀ a, Has S H (fun x => P.bwd lit x j (D-j) a) := by
  induction u with
  | zero =>
    refine ⟨G,by simpa using grow_id hG.1,hG,?_⟩
    intro j hj he a
    have eq : D-j=0 := Nat.eq_zero_of_le_zero he
    by_cases e : P.stop a
    · simpa [eq,bwd,e] using ht
    · simpa [eq,bwd,e] using hz
  | succ u ih =>
    obtain ⟨H,hH,hM,ha⟩ := ih (by omega)
    let j := D-(u+1)
    have e : D-j=u+1 := by unfold j; omega
    have e' : D-(j+1)=u := by unfold j; omega
    have ej : j+1 ≤ D := by unfold j; omega
    let val (a : α) (x : X) := P.on lit (j+1) a x && P.bwd lit x (j+1) u a
    obtain ⟨K,hK,hKM,hk⟩ := build_list hM (listing α) val (fun _ => 1) (by
      intro a _ J pre hJM
      have hl := has_keep (hH.chain.trans pre) (hL _ ej (P.colorAt (j+1) a))
      have hF := has_keep pre (ha (j+1) ej e'.le a)
      rw [e'] at hF
      obtain ⟨E,hE,hEM,he⟩ := positive_bin true hJM hl hF
      exact ⟨E,hE,hEM,by simpa [both,val,on] using he⟩)
    have hKL : Grow S.width H K (Fintype.card α) := by
      simpa [listing_len] using hK
    obtain ⟨R,hR,hRM,hr⟩ := build_list hKM (listing α) (fun a x => P.bwd lit x j (D-j) a) (fun _ => 4) (by
      intro a _ J pre hJM
      obtain ⟨E,hE,hEM,he⟩ := or_list hJM (has_keep (hH.chain.trans (hK.chain.trans pre)) hz)
        (P.outs j a) val (fun a _ => has_keep pre (hk a (listing_mem a)))
      exact ⟨E,grow_le hE (P.out_count j a),hEM,by simpa [e,bwd,val] using he⟩)
    have hRL : Grow S.width K R (4*Fintype.card α) := by
      simpa [listing_len,Nat.mul_comm] using hR
    have hRH : Grow S.width H R (5*Fintype.card α) := by
      have H₀ := grow_chain hKL hRL
      have e : Fintype.card α+4*Fintype.card α=5*Fintype.card α := by omega
      exact e ▸ H₀
    refine ⟨R,by simpa [Nat.succ_mul] using grow_chain hH hRH,hRM,?_⟩
    intro i hi hU a
    by_cases he : i=j
    · subst i
      exact hr a (listing_mem a)
    · exact has_keep hRH.chain (ha i hi (by unfold j at he; omega) a)

def side (s : Bool) (c : PairColor) := if s then c.2 else c.1

def supports (D : Nat) (x : X) (j : Nat) (s : Bool) (c : Fin 3) :=
  ((listing α).filter (fun a => decide (side s (P.colorAt j a)=c))).any (P.live lit D x j)

def output (D : Nat) (x : X) :=
  ((listing α).filter (fun a => decide (P.stop a))).any (P.fwd lit x D)

theorem supported_iff (D : Nat) (x : X) {j : Nat} (hj : j ≤ D) (s : Bool) (c : Fin 3) :
    P.supports lit D x j s c=true ↔
      ∃ t : Nat → α,P.Trail lit x D t ∧ side s (P.colorAt j (t j))=c := by
  simp only [supports,List.any_eq_true,List.mem_filter,listing_mem,decide_eq_true_eq,true_and,P.live_trace lit D x j hj]
  constructor
  · rintro ⟨a,ha,t,ht,rfl⟩
    exact ⟨t,ht,ha⟩
  · rintro ⟨t,ht,ha⟩
    exact ⟨t j,ha,t,ht,rfl⟩

theorem output_iff (D : Nat) (x : X) :
    P.output lit D x=true ↔ ∃ t : Nat → α,P.Trail lit x D t := by
  simp only [output,List.any_eq_true,List.mem_filter,listing_mem,decide_eq_true_eq,true_and,P.fwd_trace]
  constructor
  · rintro ⟨a,h₀,t,rfl,h₂,h₃,h₄⟩
    exact ⟨t,h₂,h₀,h₃,h₄⟩
  · rintro ⟨t,h₀,h₁,h₂,h₃⟩
    exact ⟨t D,h₁,t,rfl,h₀,h₂,h₃⟩

theorem all_outputs {G : List Gate} (hG : Mono S.width G)
    (hz : Has S G (fun _ => false)) (ht : Has S G (fun _ => true)) (D : Nat)
    (hL : ∀ j ≤ D,∀ c,Has S G (lit j c)) :
    ∃ H, Grow S.width G H (17*(D+1)*Fintype.card α) ∧ Mono S.width H ∧
      Has S H (P.output lit D) ∧
      ∀ (j : Fin (D+1)) s c, Has S H (fun x => P.supports lit D x j.val s c) := by
  let Q := Fintype.card α
  obtain ⟨A,hA,hMA,ha⟩ := P.build_fwd S lit hG hz D hL D le_rfl
  obtain ⟨B,hB,hMB,hb⟩ := P.build_bwd S lit hMA (has_keep hA.chain hz) (has_keep hA.chain ht) D
    (fun j hj c => has_keep hA.chain (hL j hj c)) D le_rfl
  have preB := hA.chain.trans hB.chain
  obtain ⟨C,hC,hMC,hc⟩ := build_list hMB (listing (Fin (D+1)×α))
    (fun a x => P.live lit D x a.1.val a.2) (fun _ => 1) (by
      intro a _ H pre hMH
      obtain ⟨J,hJ,hMJ,hj⟩ := positive_bin true hMH
        (has_keep (hB.chain.trans pre) (ha _ (Nat.le_of_lt_succ a.1.isLt) a.2))
        (has_keep pre (hb _ (Nat.le_of_lt_succ a.1.isLt) (by omega) a.2))
      exact ⟨J,hJ,hMJ,by simpa [both,live] using hj⟩)
  have hCL : Grow S.width B C ((D+1)*Q) := by
    simpa [listing_len,Fintype.card_prod,Q] using hC
  have preC := preB.trans hC.chain
  let Pairs := (Fin (D+1))×Bool×Fin 3
  obtain ⟨E,hE,hME,he⟩ := build_list hMC (listing Pairs)
    (fun a x => P.supports lit D x a.1.val a.2.1 a.2.2) (fun _ => Q) (by
      intro a _ H pre hMH
      let L := (listing α).filter (fun b => decide (side a.2.1 (P.colorAt a.1.val b)=a.2.2))
      obtain ⟨J,hJ,hMJ,hj⟩ := or_list hMH (has_keep (preC.trans pre) hz) L (fun b x => P.live lit D x a.1.val b)
        (fun b _ => has_keep pre (hc (a.1,b) (listing_mem _)))
      have hlen : L.length ≤ Q := (List.length_filter_le _ _).trans (listing_len α).le
      exact ⟨J,grow_le hJ hlen,hMJ,hj⟩)
  have hEL : Grow S.width C E (6*(D+1)*Q) := by
    simpa [listing_len,Fintype.card_prod,Pairs,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hE
  have preE := preC.trans hE.chain
  let L := (listing α).filter (fun a => decide (P.stop a))
  obtain ⟨F,hF,hMF,hf⟩ := or_list hME (has_keep preE hz) L (fun a x => P.fwd lit x D a)
    (fun a _ => has_keep (hB.chain.trans (hC.chain.trans hE.chain)) (ha _ le_rfl a))
  have hlen : L.length ≤ Q := (List.length_filter_le _ _).trans (listing_len α).le
  have hGrows := grow_chain hA (grow_chain hB (grow_chain hCL (grow_chain hEL (grow_le hF hlen))))
  refine ⟨F,grow_le hGrows ?_,hMF,hf,fun j s c => has_keep hF.chain (he (j,s,c) (listing_mem _))⟩
  rw [show 17*(D+1)*Fintype.card α=(17*(D+1))*Q from rfl]
  calc
    _ = (10*D+(D+1)+6*(D+1)+1)*Q := by ring
    _  ≤  _ := Nat.mul_le_mul_right Q (by omega)

end Lang

abbrev Word (D : Nat) := Heights.Row D × Heights.Row D

def shown {D : Nat} (w : Word D) (j : Nat) : PairColor :=
  if h : j < D+1 then (w.1 ⟨j,h⟩,w.2 ⟨j,h⟩) else (0,0)

theorem shown_fin {D : Nat} (w : Word D) (i : Fin (D+1)) :
    shown w i.val=(w.1 i,w.2 i) := by simp [shown,i.isLt]

def baseSign (s : Bool) : Signs := (s,!s)
def dircmp (a b : Fin 3) : Bool := decide ((a.val+1) % 3=b.val)
def dirs (a b : PairColor) : Signs := (dircmp a.1 b.1,dircmp a.2 b.2)
def sides {D : Nat} (w : Word D) (i : Nat) : Signs := dirs (shown w i) (shown w (i+1))

theorem dircmp_eq (a b : Fin 3) : dircmp a b=Heights.dir a b := by
  by_cases e : (a.val+1) % 3=b.val <;> simp [dircmp,Heights.dir,e]

theorem sides_up {D : Nat} (w : Word D) (j : Fin D) :
    sides w j.val=(Heights.up w.1 j,Heights.up w.2 j) := by
  have e := shown_fin w j.castSucc
  have f := shown_fin w j.succ
  unfold sides dirs
  change (dircmp (shown w j.castSucc.val).1 (shown w j.succ.val).1,
    dircmp (shown w j.castSucc.val).2 (shown w j.succ.val).2)=_
  rw [e,f]
  simp [Heights.up,dircmp_eq]

def follow (a : PairColor) (d : Signs) : PairColor :=
  (Heights.residue ((a.1.val:Int)+Heights.sign d.1),Heights.residue ((a.2.val:Int)+Heights.sign d.2))

theorem follow_step : ∀ (a : PairColor) (d : Signs),
    a.1≠(follow a d).1 ∧ a.2≠(follow a d).2 ∧ dirs a (follow a d)=d := by decide +kernel

theorem follow_recover : ∀ (a b : PairColor), a.1≠b.1  →  a.2≠b.2  →  follow a (dirs a b)=b := by decide +kernel

theorem follow_words {D : Nat} (w : Word D) (h : Heights.valid w.1 ∧ Heights.valid w.2) (j : Nat) (hj : j < D) :
    follow (shown w j) (sides w j)=shown w (j+1) := by
  apply follow_recover
  · exact (shown_fin w (⟨j,hj⟩ : Fin D).castSucc).symm ▸
      (shown_fin w (⟨j,hj⟩ : Fin D).succ).symm ▸ h.1 ⟨j,hj⟩
  · exact (shown_fin w (⟨j,hj⟩ : Fin D).castSucc).symm ▸
      (shown_fin w (⟨j,hj⟩ : Fin D).succ).symm ▸ h.2 ⟨j,hj⟩

def Lang.Run {α : Type} (P : Lang α) {D : Nat} (w : Word D) (t : Nat → α) : Prop :=
  P.start (t 0) ∧ P.stop (t D) ∧ (∀ j ≤ D, P.colorAt j (t j)=shown w j) ∧
    ∀ j < D, ∃ d,P.next j (t j) d=some (t (j+1))

def tally (p : Nat → Signs) (s : Bool) : Nat → Nat
  | 0 => 0
  | i+1 => tally p s i + (if p i=baseSign s then 0 else 1)

def priorDevs {D : Nat} (w : Word D) (s : Bool) (j : Nat) :=
  (Heights.before D j).filter (fun i => sides w i.val ≠ baseSign s)

theorem prior_succ {D : Nat} (w : Word D) (s : Bool) (j : Fin D) :
    priorDevs w s (j.val+1)=if sides w j.val=baseSign s then priorDevs w s j.val
      else insert j (priorDevs w s j.val) := by
  unfold priorDevs
  rw [Heights.prefix_next,Finset.filter_insert]
  by_cases e : sides w j.val=baseSign s <;> simp [e]

theorem prior_card {D : Nat} (w : Word D) (s : Bool) (j : Nat) (hj : j ≤ D) :
    (priorDevs w s j).card=tally (sides w) s j := by
  induction j with
  | zero => simp [priorDevs,Heights.before,tally]
  | succ j ih =>
    have e := prior_succ w s (⟨j,by omega⟩ : Fin D)
    change priorDevs w s (j+1)=_ at e
    rw [e,tally]
    by_cases h : sides w j=baseSign s
    · simp [h,ih (by omega)]
    · have ha : (⟨j,by omega⟩:Fin D)∉priorDevs w s j := by simp [priorDevs,Heights.before]
      simp [h,Finset.card_insert_of_notMem ha,ih (by omega)]

theorem total_devs {D : Nat} (w : Word D) (s : Bool) :
    (Heights.defect_set w s).card=tally (sides w) s D := by
  have e : Heights.defect_set w s=priorDevs w s D := by
    ext i
    simp [priorDevs,Heights.prefix_mem,Heights.mem_defect,sides_up,baseSign,Prod.mk.injEq,i.isLt] <;> tauto
  rw [e,prior_card _ _ _ le_rfl]

def cap (g a : Nat) : Fin (g+3) := ⟨min (g+2) a,by have := min_le_left (g+2) a; omega⟩

abbrev Counters (g : Nat) := PairColor × Fin (g+3) × Fin (g+3)

def costBit (s : Bool) (d : Signs) : Nat := if d=baseSign s then 0 else 1

theorem cap_step (g a b : Nat) : cap g ((cap g a).val+b)=cap g (a+b) := by
  apply Fin.ext
  change min (g+2) (min (g+2) a+b)=min (g+2) (a+b)
  by_cases e : a ≤ g+2
  · rw [min_eq_right e]
  · rw [min_eq_left (by omega : g+2 ≤ a),min_eq_left (by omega : g+2 ≤ g+2+b),min_eq_left (by omega : g+2 ≤ a+b)]

def regular (g : Nat) : Lang (Counters g) where
  start a := a.2.1=cap g 0 ∧ a.2.2=cap g 0
  stop a := a.2.1=cap g (g+2) ∧ a.2.2=cap g (g+2)
  colorAt _ a := a.1
  next _ a v := some (follow a.1 v,cap g (a.2.1.val+costBit false v),cap g (a.2.2.val+costBit true v))

theorem regular_complete {D g : Nat} (w : Word D)
    (h : Heights.valid w.1 ∧ Heights.valid w.2)
    (ha : g+2 ≤ tally (sides w) false D) (hb : g+2 ≤ tally (sides w) true D) :
    ∃ t, (regular g).Run w t := by
  let t (j : Nat) : Counters g :=
    (shown w j,cap g (tally (sides w) false j),cap g (tally (sides w) true j))
  refine ⟨t,⟨rfl,rfl⟩,?_,fun _ _ => rfl,?_⟩
  · simp only [regular,t]
    constructor <;> apply Fin.ext
    · change min (g+2) (tally (sides w) false D)=min (g+2) (g+2)
      rw [min_eq_left ha,min_self]
    · change min (g+2) (tally (sides w) true D)=min (g+2) (g+2)
      rw [min_eq_left hb,min_self]
  · intro j hj
    exact ⟨sides w j,by simp [regular,t,follow_words w h j hj,cap_step,tally,costBit]⟩

theorem regular_sound {D g : Nat} (w : Word D) {t : Nat → Counters g}
    (ht : (regular g).Run w t) :
    Heights.valid w.1 ∧ Heights.valid w.2 ∧
      g+2 ≤ tally (sides w) false D ∧ g+2 ≤ tally (sides w) true D := by
  obtain ⟨hs,he,hc,hr⟩ := ht
  have advance (j : Nat) (hj : j < D) :
      follow (shown w j) (sides w j)=shown w (j+1) ∧
      (t (j+1)).2.1=cap g ((t j).2.1.val+costBit false (sides w j)) ∧
      (t (j+1)).2.2=cap g ((t j).2.2.val+costBit true (sides w j)) := by
    obtain ⟨v,hv⟩ := hr j hj
    have e := Option.some.inj hv
    have c := congrArg Prod.fst e
    change follow (t j).1 v=(t (j+1)).1 at c
    have cu := hc j (by omega)
    have cv := hc (j+1) (by omega)
    change (t j).1=shown w j at cu
    change (t (j+1)).1=shown w (j+1) at cv
    have p := (follow_step (t j).1 v).2.2
    rw [c,cu,cv] at p
    change sides w j=v at p
    subst v
    exact ⟨cu ▸ cv ▸ c,(congrArg (fun x : Counters g => x.2.1) e).symm,
      (congrArg (fun x : Counters g => x.2.2) e).symm⟩
  have countAt (j : Nat) (hj : j ≤ D) :
      (t j).2.1=cap g (tally (sides w) false j) ∧ (t j).2.2=cap g (tally (sides w) true j) := by
    induction j with
    | zero => exact hs
    | succ j ih =>
      have h := advance j (by omega)
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      constructor
      · rw [h.2.1,h₁,cap_step,tally,costBit]
      · rw [h.2.2,h₂,cap_step,tally,costBit]
  have fst (j : Fin D) : w.1 j.castSucc≠w.1 j.succ := by
    have h := (follow_step (shown w j.val) (sides w j.val)).1
    rw [(advance _ j.isLt).1] at h
    change (shown w j.castSucc.val).1≠(shown w j.succ.val).1 at h
    rwa [shown_fin,shown_fin] at h
  have snd (j : Fin D) : w.2 j.castSucc≠w.2 j.succ := by
    have h := (follow_step (shown w j.val) (sides w j.val)).2.1
    rw [(advance _ j.isLt).1] at h
    change (shown w j.castSucc.val).2≠(shown w j.succ.val).2 at h
    rwa [shown_fin,shown_fin] at h
  have e := countAt D le_rfl
  have en₁ : (t D).2.1=cap g (g+2) := he.1
  have en₂ : (t D).2.2=cap g (g+2) := he.2
  have h₁ := congrArg Fin.val (e.1.symm.trans en₁)
  have h₂ := congrArg Fin.val (e.2.symm.trans en₂)
  exact ⟨fst,snd,by change min (g+2) _=min (g+2) (g+2) at h₁; omega,
    by change min (g+2) _=min (g+2) (g+2) at h₂; omega⟩

def deviation (s : Bool) (k : Fin 3) : Signs :=
  if k.val=0 then (s,s) else if k.val=1 then (!s,s) else (!s,!s)

theorem alt_ex : ∀ (s : Bool) (d : Signs), d≠baseSign s  → 
    ∃ a : Fin 3, deviation s a=d := by decide +kernel

theorem alt_not : ∀ (s : Bool) (k : Fin 3), deviation s k≠baseSign s := by decide +kernel

def pick (s : Bool) (d : Signs) : Fin 3 :=
  if e : d=baseSign s then 0 else Classical.choose (alt_ex s d e)

theorem pick_ok (s : Bool) (d : Signs) (h : d≠baseSign s) : deviation s (pick s d)=d := by
  unfold pick
  rw [dite_eq_right h]
  exact Classical.choose_spec (alt_ex s d h)

abbrev MarkSet (D : Nat) := Finset (Fin D × Fin 3)
abbrev SmallSet (D g : Nat) := {S : MarkSet D // S.card ≤ g}

def padded {D g : Nat} (S : SmallSet D g) (i : Fin g) : Option (Fin D×Fin 3) := S.val.toList[i.val]?

theorem padded_inj (D g : Nat) : Function.Injective (@padded D g) := by
  intro S T h
  apply Subtype.ext
  ext a
  have H (S T : SmallSet D g) (e : padded S=padded T) (ha : a∈S.val) : a∈T.val := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
    have hJ : j < g := hj.trans_le (by simpa using S.property)
    have he := congrFun e (⟨j,hJ⟩ : Fin g)
    change S.val.toList[j]?=T.val.toList[j]? at he
    rw [List.getElem?_eq_getElem hj] at he
    exact Finset.mem_toList.mp (List.mem_of_getElem? he.symm)
  exact ⟨H S T h,H T S h.symm⟩

theorem marks_bound (D g : Nat) : Fintype.card (SmallSet D g) ≤ (3*D+1)^g := by
  have h := Fintype.card_le_of_injective (padded : SmallSet D g → Fin g → Option (Fin D × Fin 3)) (padded_inj D g)
  simpa [Fintype.card_fun,Fintype.card_prod,Nat.mul_comm] using h

def markAt {D : Nat} (S : MarkSet D) (i : Fin D) : Option (Fin 3) :=
  if (i,0)∈S then some 0 else if (i,1)∈S then some 1 else if (i,2)∈S then some 2 else none

theorem mark_some {D : Nat} (S : MarkSet D) (i : Fin D) (k : Fin 3) (h : markAt S i=some k) :
    (i,k)∈S := by
  unfold markAt at h
  split at h <;> rename_i e
  · obtain rfl := Option.some.inj h
    exact e
  · split at h <;> rename_i e'
    · obtain rfl := Option.some.inj h
      exact e'
    · split at h <;> rename_i e''
      · obtain rfl := Option.some.inj h
        exact e''
      · cases h

theorem mark_only {D : Nat} (S : MarkSet D) (i : Fin D) (k : Fin 3) (h : (i,k)∈S)
    (hu : ∀ v, (i,v)∈S  →  v=k) : markAt S i=some k := by
  cases e : markAt S i with
  | some v => rw [hu v (mark_some _ _ _ e)]
  | none =>
    have ha : (i,0)∈S ∨ (i,1)∈S ∨ (i,2)∈S := by fin_cases k <;> tauto
    unfold markAt at e
    by_cases h₀ : (i,0)∈S
    · rw [ite_eq_left h₀] at e
      cases e
    · rw [ite_eq_right h₀] at e
      by_cases h₁ : (i,1)∈S
      · rw [ite_eq_left h₁] at e
        cases e
      · have h₂ := (ha.resolve_left h₀).resolve_left h₁
        rw [ite_eq_right h₁,ite_eq_left h₂] at e
        cases e

def padding {D : Nat} (s : Bool) (S : MarkSet D) (j : Nat) : Signs :=
  if h : j < D then ((markAt S ⟨j,h⟩).map (deviation s)).getD (baseSign s) else baseSign s

theorem padding_missing {D : Nat} (s : Bool) (S : MarkSet D) (i : Fin D) (h : ∀ k,(i,k)∉S) :
    padding s S i.val=baseSign s := by
  have e : markAt S i=none := by unfold markAt; rw [ite_eq_right (h 0),ite_eq_right (h 1),ite_eq_right (h 2)]
  unfold padding
  rw [dite_eq_left i.isLt]
  change ((markAt S i).map (deviation s)).getD (baseSign s)=baseSign s
  simp [e]

theorem padding_mark {D : Nat} (s : Bool) (S : MarkSet D) (i : Fin D) (k : Fin 3) (h : (i,k)∈S)
    (hu : ∀ v, (i,v)∈S  →  v=k) : padding s S i.val=deviation s k := by
  simp [padding,i.isLt,mark_only S i k h hu]

theorem insert_prior {D : Nat} (s : Bool) (S : MarkSet D) (i : Fin D) (k : Fin 3) {j : Nat} (hj : j < i.val) :
    padding s (insert (i,k) S) j=padding s S j := by
  have hj' : j < D := hj.trans i.isLt
  have he : (⟨j,hj'⟩:Fin D)≠i := fun eq => (Nat.ne_of_lt hj) (congrArg Fin.val eq)
  simp [padding,hj',markAt,Finset.mem_insert,Prod.mk.injEq,he]

def play (p : Nat → Signs) (c : PairColor) : Nat → PairColor
  | 0 => c
  | j+1 => follow (play p c j) (p j)

theorem play_prefix {p q : Nat → Signs} (c : PairColor) (j : Nat) (h : ∀ i < j,p i=q i) :
    play p c j=play q c j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [play,play,ih (fun i hi => h i (by omega)),h j (by omega)]

def wordOf {D : Nat} (x : Nat → PairColor) : Word D :=
  (fun i => (x i.val).1,fun i => (x i.val).2)

theorem shown_wordOf {D : Nat} (x : Nat → PairColor) {j : Nat} (hj : j ≤ D) :
    shown (wordOf (D:=D) x) j=x j := by simp [shown,wordOf,show j < D+1 by omega]

def genWord {D : Nat} (s : Bool) (c : PairColor) (S : MarkSet D) : Word D :=
  wordOf (play (padding s S) c)

theorem play_words {D : Nat} (w : Word D) (h : Heights.valid w.1 ∧ Heights.valid w.2) (j : Nat) (hj : j ≤ D) :
    play (sides w) (shown w 0) j=shown w j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [play,ih (by omega),follow_words w h j (by omega)]

abbrev Slow (D g : Nat) := (Bool×PairColor×SmallSet D g) ⊕ (Bool×PairColor)

def emptyMarks (D g : Nat) : SmallSet D g := ⟨∅,by simp⟩

def exNext {D g : Nat} (allow : Word D → Prop) (j : Nat) (a : Slow D g) (d : Signs) :
    Option (Slow D g) :=
    if hj : j < D then
    match a with
    | .inl r =>
      if d=baseSign r.1 then some (.inl r) else
      let N := insert ((⟨j,hj⟩ : Fin D),pick r.1 d) r.2.2.val
      if hN : N.card ≤ g then some (.inl (r.1,r.2.1,⟨N,hN⟩))
      else if allow (genWord r.1 r.2.1 N) then
        some (.inr (r.1,follow (play (padding r.1 r.2.2.val) r.2.1 j) d)) else none
    | .inr r =>
      if d=baseSign r.1 then some (.inr (r.1,follow r.2 d)) else none
    else none

def exceptional {D g : Nat} (allow : Word D → Prop) : Lang (Slow D g) where
  start
    | .inl a => a.2.2=emptyMarks D g
    | .inr _ => False
  stop
    | .inl a => allow (genWord a.1 a.2.1 a.2.2.val)
    | .inr _ => True
  colorAt j
    | .inl a => play (padding a.1 a.2.2.val) a.2.1 j
    | .inr a => a.2
  next := exNext allow

def historical {D : Nat} (S : MarkSet D) (j : Nat) := ∀ p∈S,p.1.val < j

theorem history_missing {D : Nat} {S : MarkSet D} {i : Fin D} (h : historical S i.val) :
    ∀ k,(i,k)∉S := fun k hk => (Nat.lt_irrefl _ (h (i,k) hk)).elim

theorem history_mono {D : Nat} {S : MarkSet D} {i j : Nat} (h : historical S i) (e : i ≤ j) :
    historical S j := fun a ha => (h a ha).trans_le e

theorem history_insert {D : Nat} (S : MarkSet D) (i : Fin D) (k : Fin 3) (h : historical S i.val) :
    historical (insert (i,k) S) (i.val+1) := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · simp
  · exact (h a ha).trans (Nat.lt_succ_self _)

theorem add_mark {D : Nat} (s : Bool) {S : MarkSet D} (i : Fin D) (k : Fin 3) (h : historical S i.val) :
    padding s (insert (i,k) S) i.val=deviation s k := by
  apply padding_mark
  · exact Finset.mem_insert_self _ _
  · intro v hv
    rcases Finset.mem_insert.mp hv with e | e
    · exact (Prod.mk.inj e).2
    · exact False.elim (history_missing h v e)

theorem gen_equal {D : Nat} (w : Word D) (s : Bool) (c : PairColor) (S : MarkSet D)
    (h : ∀ i ≤ D,play (padding s S) c i = shown w i) : genWord s c S=w := by
  apply Prod.ext <;> funext i
  · exact congrArg Prod.fst ((h i.val (Nat.le_of_lt_succ i.isLt)).trans (shown_fin w i))
  · exact congrArg Prod.snd ((h i.val (Nat.le_of_lt_succ i.isLt)).trans (shown_fin w i))

theorem exceptional_sound {D g : Nat} (w : Word D) (allow : Word D → Prop) {t : Nat → Slow D g}
    (ht : (exceptional (g:=g) allow).Run w t) : allow w := by
  obtain ⟨hs,hf,hc,hr⟩ := ht
  let ok (j : Nat) (a : Slow D g) : Prop := match a with
    | .inl r => historical r.2.2.val j ∧ ∀ i ≤ j,play (padding r.1 r.2.2.val) r.2.1 i=shown w i
    | .inr r => ∃ c S, historical S j ∧ allow (genWord r.1 c S) ∧
        (∀ i ≤ j,play (padding r.1 S) c i=shown w i) ∧ r.2=shown w j
  have state (j : Nat) (hj : j ≤ D) : ok j (t j) := by
    induction j with
    | zero =>
      cases e : t 0 with
      | inl r =>
        refine ⟨?_,?_⟩
        · have es : r.2.2=emptyMarks D g := by simpa [e,exceptional] using hs
          simp [es,emptyMarks,historical]
        · intro i hi
          have he : i=0 := by omega
          subst i
          simpa [e,exceptional] using hc 0 (by omega)
      | inr r => exact False.elim (by simpa [e,exceptional] using hs)
    | succ j ih =>
      obtain ⟨d,hd⟩ := hr j (by omega)
      have hold := ih (by omega)
      have now := hc (j+1) hj
      have hD : j < D := by omega
      cases e : t j with
      | inl r =>
        rw [e] at hold
        obtain ⟨hg,he⟩ := (show historical r.2.2.val j ∧
          ∀ i ≤ j,play (padding r.1 r.2.2.val) r.2.1 i=shown w i from hold)
        change exNext allow j (t j) d=some (t (j+1)) at hd
        rw [exNext,dite_eq_left hD,e] at hd
        dsimp only at hd
        by_cases hd' : d=baseSign r.1
        · rw [ite_eq_left hd'] at hd
          have tt := (Option.some.inj hd).symm
          rw [tt]
          refine ⟨history_mono hg (by omega),?_⟩
          intro i hi
          by_cases H : i ≤ j
          · exact he i H
          · have ei : i=j+1 := by omega
            subst i
            simpa [tt,exceptional] using now
        · rw [ite_eq_right hd'] at hd
          let p : Fin D := ⟨j,hD⟩
          let N := insert (p,pick r.1 d) r.2.2.val
          change (if hN : N.card ≤ g then
              some (Sum.inl (r.1,r.2.1,(⟨N,hN⟩ : SmallSet D g)))
            else if allow (genWord r.1 r.2.1 N) then
              some (.inr (r.1,follow (play (padding r.1 r.2.2.val) r.2.1 j) d)) else none) = _ at hd
          have hPrior (i : Nat) (hi : i ≤ j) :
              play (padding r.1 N) r.2.1 i=shown w i :=
            (play_prefix r.2.1 i (fun k hk => insert_prior _ _ _ _ (by change k < j; omega))).trans (he i hi)
          have hHist : historical N (j+1) := history_insert _ p _ hg
          by_cases hN : N.card ≤ g
          · rw [dite_eq_left hN] at hd
            have tt := (Option.some.inj hd).symm
            rw [tt]
            refine ⟨hHist,?_⟩
            intro i hi
            by_cases H : i ≤ j
            · exact hPrior i H
            · have ei : i=j+1 := by omega
              subst i
              simpa only [tt,exceptional] using now
          · rw [dite_eq_right hN] at hd
            by_cases hOk : allow (genWord r.1 r.2.1 N)
            · rw [ite_eq_left hOk] at hd
              have tt := (Option.some.inj hd).symm
              rw [tt]
              have hNow : follow (play (padding r.1 r.2.2.val) r.2.1 j) d=shown w (j+1) := by
                simpa only [tt,exceptional] using now
              refine ⟨r.2.1,N,hHist,hOk,?_,hNow⟩
              intro i hi
              by_cases H : i ≤ j
              · exact hPrior i H
              · have ei : i=j+1 := by omega
                subst i
                have hNew : padding r.1 N j=d := (add_mark _ p _ hg).trans (pick_ok _ _ hd')
                rw [play,hNew,hPrior j le_rfl,←he j le_rfl]
                exact hNow
            · rw [ite_eq_right hOk] at hd
              cases hd
      | inr r =>
        rw [e] at hold
        obtain ⟨c,S,hist,hOK,hMatch,hCol⟩ := (show ∃ c S, historical S j ∧ allow (genWord r.1 c S) ∧
          (∀ i ≤ j,play (padding r.1 S) c i=shown w i) ∧ r.2=shown w j from hold)
        change exNext allow j (t j) d=some (t (j+1)) at hd
        rw [exNext,dite_eq_left hD,e] at hd
        dsimp only at hd
        by_cases hD' : d=baseSign r.1
        · rw [ite_eq_left hD'] at hd
          have tt := (Option.some.inj hd).symm
          rw [tt]
          have hNow : follow r.2 d=shown w (j+1) := by simpa only [tt,exceptional] using now
          refine ⟨c,S,history_mono hist (by omega),hOK,?_,hNow⟩
          intro i hi
          by_cases h : i ≤ j
          · exact hMatch i h
          · have e : i=j+1 := by omega
            subst i
            have hm : padding r.1 S j=baseSign r.1 :=
              padding_missing _ _ ⟨j,hD⟩ (history_missing hist)
            rw [play,hm,←hD',hMatch j le_rfl,←hCol]
            exact hNow
        · rw [ite_eq_right hD'] at hd
          cases hd
  have h := state D le_rfl
  cases e : t D with
  | inl r =>
    rw [e] at h
    have hW : genWord r.1 r.2.1 r.2.2.val=w := gen_equal _ _ _ _ h.2
    simpa only [e,exceptional,hW] using hf
  | inr r =>
    rw [e] at h
    obtain ⟨c,S,hist,hOK,hm,hc⟩ := h
    exact gen_equal _ _ _ _ hm ▸ hOK

def asMark {D : Nat} (w : Word D) (s : Bool) : Fin D ↪ (Fin D×Fin 3) where
  toFun i := (i,pick s (sides w i.val))
  inj' := fun _ _ h => congrArg Prod.fst h

def marked {D : Nat} (w : Word D) (s : Bool) (j : Nat) :=
  (priorDevs w s j).map (asMark w s)

theorem mark_hist {D : Nat} (w : Word D) (s : Bool) (j : Nat) : historical (marked w s j) j := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
  exact (Heights.prefix_mem i).mp (Finset.mem_filter.mp hi).1

theorem mark_succ {D : Nat} (w : Word D) (s : Bool) (j : Fin D) :
    marked w s (j.val+1)=if sides w j.val=baseSign s then marked w s j.val
      else insert (j,pick s (sides w j.val)) (marked w s j.val) := by
  unfold marked
  rw [prior_succ]
  split <;> simp [asMark] <;> rfl

theorem mark_zero {D : Nat} (w : Word D) (s : Bool) : marked w s 0=∅ := by
  simp [marked,priorDevs,Heights.before]

theorem mark_count {D : Nat} (w : Word D) (s : Bool) (j : Nat) (hj : j ≤ D) :
    (marked w s j).card=tally (sides w) s j := by simp [marked,prior_card w s j hj]

theorem mark_mono {D : Nat} (w : Word D) (s : Bool) {j k : Nat} (hk : j ≤ k) :
    marked w s j⊆marked w s k := by
  apply Finset.map_subset_map.mpr
  exact Finset.filter_subset_filter _ (Heights.prefix_mono hk)

theorem padded_agrees {D : Nat} (w : Word D) (s : Bool) (j : Nat) (i : Fin D) (hi : i.val < j) :
    padding s (marked w s j) i.val=sides w i.val := by
  have hm (k : Fin 3) (hk : (i,k)∈marked w s j) :
      sides w i.val≠baseSign s ∧ k=pick s (sides w i.val) := by
    obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hk
    change (a,pick s (sides w a.val))=(i,k) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨(Finset.mem_filter.mp ha).2,rfl⟩
  by_cases h : sides w i.val=baseSign s
  · rw [h]
    exact padding_missing _ _ _ (fun k hk => (hm k hk).1 h)
  · have hu : i∈priorDevs w s j := Finset.mem_filter.mpr ⟨(Heights.prefix_mem i).mpr hi,h⟩
    exact (padding_mark _ _ _ _ (Finset.mem_map.mpr ⟨i,hu,rfl⟩) (fun v hv => (hm v hv).2)).trans (pick_ok _ _ h)

theorem play_marked {D : Nat} (w : Word D) (h : Heights.valid w.1 ∧ Heights.valid w.2)
    (s : Bool) (p j : Nat) (hj : j ≤ D) (hjp : j ≤ p) :
    play (padding s (marked w s p)) (shown w 0) j=shown w j := by
  have ho (i : Nat) (hi : i < j) : padding s (marked w s p) i=sides w i := by
    have hI : i < D := hi.trans_le hj
    have hP : i < p := hi.trans_le hjp
    exact padded_agrees w s p ⟨i,hI⟩ hP
  exact (play_prefix (shown w 0) _ ho).trans (play_words w h j hj)

theorem exceptional_complete {D g : Nat} (w : Word D) (allow : Word D → Prop)
    (hv : Heights.valid w.1 ∧ Heights.valid w.2) (ha : allow w)
    (s : Bool) (hn : tally (sides w) s D ≤ g+1) :
    ∃ t,(exceptional (g:=g) allow).Run w t := by
  let t (j : Nat) : Slow D g :=
    if h : (marked w s j).card ≤ g then .inl (s,shown w 0,⟨marked w s j,h⟩)
    else .inr (s,shown w j)
  have hfull : (marked w s D).card ≤ g+1 := (mark_count w s D le_rfl).trans_le hn
  have gen : genWord s (shown w 0) (marked w s D)=w :=
    gen_equal _ _ _ _ (fun i hi => play_marked w hv s D i hi hi)
  have saturated (j : Nat) (hj : j ≤ D) (h : ¬(marked w s j).card ≤ g) : marked w s j=marked w s D :=
    Finset.eq_of_subset_of_card_le (mark_mono w s hj) (by omega)
  refine ⟨t,?_,?_,?_,?_⟩
  · unfold t
    rw [dite_eq_left (show (marked w s 0).card ≤ g by simp [mark_zero])]
    change _ = emptyMarks D g
    exact Subtype.ext (mark_zero _ _)
  · unfold t
    split
    · simpa [exceptional,gen] using ha
    · trivial
  · intro j hj
    unfold t
    split
    · exact play_marked w hv s j j hj le_rfl
    · rfl
  · intro j hj
    let ji : Fin D := ⟨j,hj⟩
    let d := sides w j
    have step : marked w s (j+1)=if d=baseSign s then marked w s j
        else insert (ji,pick s d) (marked w s j) := mark_succ w s ji
    refine ⟨d,?_⟩
    change exNext allow j (t j) d=some (t (j+1))
    by_cases hg : (marked w s j).card ≤ g
    · have tt : t j=.inl (s,shown w 0,⟨marked w s j,hg⟩) := dif_pos hg
      rw [tt]
      rw [exNext,dite_eq_left hj]
      dsimp only
      by_cases h : d=baseSign s
      · rw [ite_eq_left h] at step
        have hG : (marked w s (j+1)).card ≤ g := step.symm ▸ hg
        have hT : t (j+1)=.inl (s,shown w 0,⟨marked w s (j+1),hG⟩) := dif_pos hG
        rw [hT,ite_eq_left h]
        have E : (⟨marked w s j,hg⟩ : SmallSet D g)=⟨marked w s (j+1),hG⟩ :=
          Subtype.ext step.symm
        exact congrArg (fun U : SmallSet D g => some (Sum.inl (s,shown w 0,U))) E
      · rw [ite_eq_right h] at step
        rw [ite_eq_right h]
        by_cases hG : (marked w s (j+1)).card ≤ g
        · have hT : t (j+1)=.inl (s,shown w 0,⟨marked w s (j+1),hG⟩) := dif_pos hG
          have hFee : (insert (ji,pick s d) (marked w s j)).card ≤ g := step ▸ hG
          rw [hT,dite_eq_left hFee]
          have E : (⟨insert (ji,pick s d) (marked w s j),hFee⟩ : SmallSet D g)=⟨marked w s (j+1),hG⟩ :=
            Subtype.ext step.symm
          exact congrArg (fun U : SmallSet D g => some (Sum.inl (s,shown w 0,U))) E
        · have hT : t (j+1)=.inr (s,shown w (j+1)) := dif_neg hG
          have hEq : insert (ji,pick s d) (marked w s j)=marked w s D :=
            step.symm.trans (saturated (j+1) (by omega) hG)
          have he : allow (genWord s (shown w 0) (insert (ji,pick s d) (marked w s j))) := by rw [hEq,gen]; exact ha
          have hFee : ¬(insert (ji,pick s d) (marked w s j)).card ≤ g := step ▸ hG
          rw [hT,dite_eq_right hFee,ite_eq_left he,play_marked w hv s j j (by omega) le_rfl]
          exact congrArg (fun x => some (Sum.inr (s,x))) (follow_words w hv j hj)
    · have hAll := saturated j (by omega) hg
      have hStep : d=baseSign s := by
        by_contra hn
        have he : (ji,pick s d)∈marked w s D := by
          apply Finset.mem_map.mpr
          exact ⟨ji,Finset.mem_filter.mpr ⟨(Heights.prefix_mem ji).mpr hj,hn⟩,rfl⟩
        rw [←hAll] at he
        exact Nat.lt_irrefl _ (mark_hist w s j _ he)
      rw [ite_eq_left hStep] at step
      have hG : ¬(marked w s (j+1)).card ≤ g := step.symm ▸ hg
      have hT : t (j+1)=.inr (s,shown w (j+1)) := dif_neg hG
      have tt : t j=.inr (s,shown w j) := dif_neg hg
      rw [tt,hT]
      rw [exNext,dite_eq_left hj]
      dsimp only
      rw [ite_eq_left hStep]
      exact congrArg (fun x => some (Sum.inr (s,x))) (follow_words w hv j hj)

def Lang.join {α β : Type} (P : Lang α) (Q : Lang β) : Lang (α⊕β) where
  start := Sum.elim P.start Q.start
  stop := Sum.elim P.stop Q.stop
  next j
    | .inl a,d => (P.next j a d).map Sum.inl
    | .inr b,d => (Q.next j b d).map Sum.inr
  colorAt j := Sum.elim (P.colorAt j) (Q.colorAt j)

theorem join_left {α β : Type} (P : Lang α) (Q : Lang β) {D : Nat} {w : Word D} {t : Nat → α}
    (h : P.Run w t) : (P.join Q).Run w (Sum.inl ∘ t) := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro j hj
  obtain ⟨d,h⟩ := h.2.2.2 j hj
  exact ⟨d,by simp [Lang.join,Function.comp_def,h]⟩

theorem join_right {α β : Type} (P : Lang α) (Q : Lang β) {D : Nat} {w : Word D} {t : Nat → β}
    (h : Q.Run w t) : (P.join Q).Run w (Sum.inr ∘ t) := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro j hj
  obtain ⟨d,h⟩ := h.2.2.2 j hj
  exact ⟨d,by simp [Lang.join,Function.comp_def,h]⟩

theorem join_sound {α β : Type} (P : Lang α) (Q : Lang β) {D : Nat} {w : Word D} {t : Nat → α⊕β}
    (h : (P.join Q).Run w t) : (∃ t,P.Run w t) ∨ ∃ t,Q.Run w t := by
  cases e : t 0 with
  | inl a =>
    let u (j : Nat) := t j |>.elim id (fun _ => a)
    have hu (j : Nat) (hj : j ≤ D) : t j=.inl (u j) := by
      induction j with
      | zero => simp [u,e]
      | succ j ih =>
        obtain ⟨d,hd⟩ := h.2.2.2 j (by omega)
        rw [ih (by omega)] at hd
        change (P.next j (u j) d).map Sum.inl = _ at hd
        rcases ht : P.next j (u j) d with _ | a
        · simp [ht] at hd
        · have hs : t (j+1)=.inl a := (Option.some.inj (by simpa [ht] using hd)).symm
          simpa [hs,u]
    refine Or.inl ⟨u,⟨?_,?_,?_,?_⟩⟩
    · simpa [hu 0 (by omega),Lang.join] using h.1
    · simpa [hu D le_rfl,Lang.join] using h.2.1
    · intro j hj
      simpa [hu j hj,Lang.join] using h.2.2.1 j hj
    · intro j hj
      obtain ⟨d,hd⟩ := h.2.2.2 j hj
      rw [hu j (by omega),hu (j+1) (by omega)] at hd
      change (P.next j (u j) d).map Sum.inl = _ at hd
      rcases ht : P.next j (u j) d with _ | a
      · simp [ht] at hd
      · exact ⟨d,by simpa [ht] using hd⟩
  | inr a =>
    let u (j : Nat) := t j |>.elim (fun _ => a) id
    have hu (j : Nat) (hj : j ≤ D) : t j=.inr (u j) := by
      induction j with
      | zero => simp [u,e]
      | succ j ih =>
        obtain ⟨d,hd⟩ := h.2.2.2 j (by omega)
        rw [ih (by omega)] at hd
        change (Q.next j (u j) d).map Sum.inr = _ at hd
        rcases ht : Q.next j (u j) d with _ | a
        · simp [ht] at hd
        · have hs : t (j+1)=.inr a := (Option.some.inj (by simpa [ht] using hd)).symm
          simpa [hs,u]
    refine Or.inr ⟨u,⟨?_,?_,?_,?_⟩⟩
    · simpa [hu 0 (by omega),Lang.join] using h.1
    · simpa [hu D le_rfl,Lang.join] using h.2.1
    · intro j hj
      simpa [hu j hj,Lang.join] using h.2.2.1 j hj
    · intro j hj
      obtain ⟨d,hd⟩ := h.2.2.2 j hj
      rw [hu j (by omega),hu (j+1) (by omega)] at hd
      change (Q.next j (u j) d).map Sum.inr = _ at hd
      rcases ht : Q.next j (u j) d with _ | a
      · simp [ht] at hd
      · exact ⟨d,by simpa [ht] using hd⟩

abbrev Point (h D : Nat) := Fin (h+1) × Fin (D+1)

def neighbor {h D : Nat} (a b : Point h D) :=
  (a.1=b.1 ∧ (a.2.val+1=b.2.val ∨ b.2.val+1=a.2.val)) ∨
  (a.2=b.2 ∧ (a.1.val+1=b.1.val ∨ b.1.val+1=a.1.val))

def pos (h : Nat) {D : Nat} (s : Bool) (j : Fin (D+1)) : Point h D := ((if s then Fin.last h else 0),j)

def coloring {h D : Nat} (G : SimpleGraph (Point h D)) (f : Point h D → Fin 3) :=
  ∀ a b,G.Adj a b  →  f a≠f b

def borders {h D : Nat} (G : SimpleGraph (Point h D)) :=
  ∀ (s : Bool) (j : Fin D),G.Adj (pos h s j.castSucc) (pos h s j.succ)

def allows {h D : Nat} (G : SimpleGraph (Point h D)) (w : Word D) :=
  ∃ f : Point h D → Fin 3, coloring G f ∧
    ∀ j, f (pos h false j)=w.1 j ∧ f (pos h true j)=w.2 j

theorem adjacent_fin {D : Nat} {a b : Fin (D+1)} (h : a.val+1=b.val) :
    ∃ j : Fin D,j.castSucc=a ∧ j.succ=b := by
  have h' := b.isLt
  exact ⟨⟨a.val,by omega⟩,Fin.ext rfl,Fin.ext h⟩

theorem full_allowed {h D : Nat} (G : SimpleGraph (Point h D))
    (hg : ∀ a b,G.Adj a b  →  neighbor a b) {w : Word D} (hw : Heights.fits h w) : allows G w := by
  obtain ⟨f,ha,hb,hRows,hCols⟩ := hw
  refine ⟨fun z => f z.1 z.2,?_,fun j => ?_⟩
  · rintro ⟨r,i⟩ ⟨s,j⟩ he
    have hh := hg _ _ he
    rcases hh with ⟨e,k | k⟩ | ⟨e,k | k⟩
    · change r=s at e
      subst s
      obtain ⟨a,rfl,rfl⟩ := adjacent_fin k
      exact hRows r a
    · change r=s at e
      subst s
      obtain ⟨a,rfl,rfl⟩ := adjacent_fin k
      exact (hRows r a).symm
    · change i=j at e
      subst j
      obtain ⟨a,rfl,rfl⟩ := adjacent_fin k
      exact hCols a i
    · change i=j at e
      subst j
      obtain ⟨a,rfl,rfl⟩ := adjacent_fin k
      exact (hCols a i).symm
  · exact ⟨congrFun ha j,congrFun hb j⟩

theorem allowed_proper {h D : Nat} {G : SimpleGraph (Point h D)} (hb : borders G) {w : Word D}
    (ha : allows G w) : Heights.valid w.1 ∧ Heights.valid w.2 := by
  obtain ⟨f,hf,h⟩ := ha
  constructor
  · intro j
    exact (h j.castSucc).1 ▸ (h j.succ).1 ▸ hf _ _ (hb false j)
  · intro j
    exact (h j.castSucc).2 ▸ (h j.succ).2 ▸ hf _ _ (hb true j)

abbrev Room (h D : Nat) := Counters (D-h) ⊕ Slow D (D-h)

def machine {h D : Nat} (G : SimpleGraph (Point h D)) : Lang (Room h D) :=
  (regular (D-h)).join (exceptional (allows G))

theorem room_card (h D : Nat) : Fintype.card (Room h D) ≤ 117*(D-h+1)^2*(3*D+1)^(D-h) := by
  let g := D-h
  let a := (g+1)^2
  let K := (3*D+1)^g
  have hK : 1 ≤ K := (show 0 < K by unfold K; positivity)
  have ha : 1 ≤ a := (show 0 < a by unfold a; positivity)
  have hQ : (g+3)^2  ≤  9*a := by
    have h : g+3 ≤ 3*(g+1) := by omega
    calc
      _  ≤  (3*(g+1))^2 := by simp only [pow_two]; exact Nat.mul_le_mul h h
      _ = _ := by unfold a; ring
  have h₁ : 9*(g+3)^2 ≤ 81*(a*K) :=
    calc
      _  ≤  9*(9*a) := Nat.mul_le_mul_left _ hQ
      _ = 81*a := by ring
      _  ≤  _ := by simpa only [Nat.mul_one,Nat.mul_assoc] using Nat.mul_le_mul_left (81*a) hK
  have h₂ : 18*Fintype.card (SmallSet D g) ≤ 18*(a*K) :=
    (Nat.mul_le_mul_left _ (marks_bound D g)).trans
      (Nat.mul_le_mul_left _ (by simpa only [one_mul] using Nat.mul_le_mul_right K ha))
  have h₃ : 18 ≤ 18*(a*K) :=
    by have hp := Nat.mul_le_mul ha hK; simpa using Nat.mul_le_mul_left 18 hp
  have e : Fintype.card (Room h D)=9*(g+3)^2+18*Fintype.card (SmallSet D g)+18 := by
    simp only [Room,Counters,Slow,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    unfold g
    ring
  rw [e]
  change _  ≤  117*a*K
  rw [Nat.mul_assoc]
  omega

theorem language {h D : Nat} (h₁ : 1 ≤ h) (h₂ : h ≤ D) (G : SimpleGraph (Point h D))
    (hg : ∀ a b,G.Adj a b  →  neighbor a b) (hb : borders G) (w : Word D) :
    (∃ t,(machine G).Run w t) ↔ allows G w := by
  constructor
  · rintro ⟨t,ht⟩
    rcases join_sound (regular (D-h)) (exceptional (allows G)) ht with ⟨r,hr⟩ | ⟨s,hs⟩
    · obtain ⟨ha,hb,hp,hm⟩ := regular_sound w hr
      by_contra hn
      have H : ¬ Heights.fits h w := fun hf => hn (full_allowed G hg hf)
      have he := Heights.rejection_distance h₁ h₂ w ((Heights.mem_rejected w).mpr ⟨ha,hb,H⟩)
      unfold Heights.distance at he
      rw [total_devs,total_devs] at he
      have hl : D-h+2 ≤ min (tally (sides w) false D) (tally (sides w) true D) :=
        le_min hp hm
      omega
    · exact exceptional_sound w _ hs
  · intro ha
    have hp := allowed_proper hb ha
    by_cases hT : D-h+2 ≤ tally (sides w) false D ∧ D-h+2 ≤ tally (sides w) true D
    · obtain ⟨t,ht⟩ := regular_complete w hp hT.1 hT.2
      exact ⟨_,join_left (regular (D-h)) (exceptional (allows G)) ht⟩
    · have hi : ∃ s : Bool,tally (sides w) s D ≤ D-h+1 := by
        by_cases hp : D-h+2 ≤ tally (sides w) false D
        · exact ⟨true,by have h := fun hh => hT ⟨hp,hh⟩; omega⟩
        · exact ⟨false,by omega⟩
      obtain ⟨s,hs⟩ := hi
      obtain ⟨t,ht⟩ := exceptional_complete w (allows G) hp ha s hs
      exact ⟨_,join_right (regular (D-h)) (exceptional (allows G)) ht⟩

abbrev Lists (D : Nat) := (Fin (D+1) → Fin 3 → Bool) × (Fin (D+1) → Fin 3 → Bool)

def isGood {h D : Nat} (G : SimpleGraph (Point h D)) (X : Lists D) (f : Point h D → Fin 3) :=
  coloring G f ∧ ∀ j,X.1 j (f (pos h false j))=true ∧ X.2 j (f (pos h true j))=true

def vertexLit {D : Nat} (j : Nat) (c : PairColor) (X : Lists D) :=
  if h : j < D+1 then X.1 ⟨j,h⟩ c.1 && X.2 ⟨j,h⟩ c.2 else false

theorem read_word {D : Nat} (w : Word D) (X : Lists D) :
    (∀ j ≤ D,vertexLit j (shown w j) X=true) ↔ ∀ j : Fin (D+1),X.1 j (w.1 j)=true ∧ X.2 j (w.2 j)=true := by
  constructor
  · intro h j
    simpa [vertexLit,j.isLt,shown_fin,Bool.and_eq_true] using h j.val (Nat.le_of_lt_succ j.isLt)
  · intro h j hj
    let i : Fin (D+1) := ⟨j,by omega⟩
    have he := h i
    simpa [vertexLit,i,i.isLt,shown_fin,shown,Bool.and_eq_true] using he

theorem run_is_trail {D : Nat} {α : Type} (P : Lang α) (w : Word D) (X : Lists D) {t : Nat → α}
    (h : P.Run w t) (hl : ∀ j ≤ D,vertexLit j (shown w j) X=true) :
    P.Trail vertexLit X D t :=
  ⟨h.1,h.2.1,fun j hj => by
    change vertexLit j (P.colorAt j (t j)) X=true
    rw [h.2.2.1 j hj]
    exact hl j hj,h.2.2.2⟩

theorem trail_is_run {D : Nat} {α : Type} (P : Lang α) (X : Lists D) {t : Nat → α}
    (h : P.Trail vertexLit X D t) :
    let w := wordOf (D:=D) (fun j => P.colorAt j (t j))
    P.Run w t ∧ ∀ j ≤ D,vertexLit j (shown w j) X=true := by
  exact ⟨⟨h.1,h.2.1,fun j hj => (shown_wordOf (D:=D) (fun i => P.colorAt i (t i)) hj).symm,h.2.2.2⟩,
    fun j hj => by rw [shown_wordOf (D:=D) (fun i => P.colorAt i (t i)) hj]; exact h.2.2.1 j hj⟩

theorem path_good {h D : Nat} (G : SimpleGraph (Point h D)) (h₁ : 1 ≤ h) (h₂ : h ≤ D)
    (hg : ∀ a b,G.Adj a b  →  neighbor a b) (hb : borders G) (X : Lists D) (j : Fin (D+1))
    (s : Bool) (test : Fin 3 → Prop) :
    (∃ t : Nat → Room h D,(machine G).Trail vertexLit X D t ∧ test (Lang.side s ((machine G).colorAt j.val (t j.val)))) ↔
      ∃ f : Point h D → Fin 3,isGood G X f ∧ test (f (pos h s j)) := by
  constructor
  · rintro ⟨t,ht,hTest⟩
    let w := wordOf (D:=D) (fun j => (machine G).colorAt j (t j))
    obtain ⟨hR,hL⟩ := trail_is_run (D:=D) (machine G) X ht
    obtain ⟨f,hf,he⟩ := (language h₁ h₂ G hg hb w).mp ⟨t,hR⟩
    have hV := (read_word w X).mp hL
    refine ⟨f,⟨hf,fun i => ?_⟩,?_⟩
    · rw [(he i).1,(he i).2]
      exact hV i
    · cases s
      · rw [(he j).1]; exact hTest
      · rw [(he j).2]; exact hTest
  · rintro ⟨f,⟨hf,hL⟩,hTest⟩
    let w : Word D := (fun j => f (pos h false j),fun j => f (pos h true j))
    obtain ⟨t,ht⟩ := (language h₁ h₂ G hg hb w).mpr ⟨f,hf,fun j => ⟨rfl,rfl⟩⟩
    refine ⟨t,run_is_trail (machine G) w X ht ((read_word w X).mpr hL),?_⟩
    rw [ht.2.2.1 j.val (Nat.le_of_lt_succ j.isLt),shown_fin w j]
    cases s <;> exact hTest

theorem ordered_subs {h D : Nat} (G : SimpleGraph (Point h D)) (h₁ : 1 ≤ h) (h₂ : h ≤ D)
    (hg : ∀ a b,G.Adj a b  →  neighbor a b) (hb : borders G) (X : Lists D) :
    ((machine G).output vertexLit D X=true ↔ ∃ f,isGood G X f) ∧
    ∀ (j : Fin (D+1)) s c, (machine G).supports vertexLit D X j.val s c=true ↔
      ∃ f,isGood G X f ∧ f (pos h s j)=c := by
  refine ⟨?_,?_⟩
  · rw [Lang.output_iff]
    simpa only [and_true] using path_good G h₁ h₂ hg hb X 0 false (fun _ => True)
  · intro j s c
    rw [Lang.supported_iff _ _ _ _ (Nat.le_of_lt_succ j.isLt)]
    exact path_good G h₁ h₂ hg hb X j s (fun k => k=c)

def sideWord {D : Nat} (A : Fin (D+1) → Fin 3 → Bool) :=
  (List.ofFn (fun j : Fin (D+1) => List.ofFn (A j))).flatten

def width (D : Nat) := 6*(D+1)+2
def input {D : Nat} (X : Lists D) := sideWord X.1 ++ sideWord X.2 ++ [false,true]

def splitWord {D : Nat} (A : Fin (D+1) → Fin 3 → Bool) (i : Fin ((D+1)*3)) :=
  A ⟨i.val/3,by have := i.isLt; omega⟩ ⟨i.val % 3,Nat.mod_lt _ (by decide)⟩

theorem split_into {D : Nat} (A : Fin (D+1) → Fin 3 → Bool) (j : Fin (D+1)) (c : Fin 3)
    (h : j.val*3+c.val < (D+1)*3) : splitWord A ⟨j.val*3+c.val,h⟩=A j c := by
  unfold splitWord
  congr 1 <;> apply Fin.ext
  · change (j.val*3+c.val)/3=j.val
    have h := c.isLt
    omega
  · change (j.val*3+c.val) % 3=c.val
    have h := c.isLt
    omega

theorem word_form {D : Nat} (A : Fin (D+1) → Fin 3 → Bool) :
    sideWord A=List.ofFn (splitWord A) := by
  rw [List.ofFn_mul]
  unfold sideWord
  congr 1
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext c
  exact (split_into A j c _).symm

theorem word_len {D : Nat} (A : Fin (D+1) → Fin 3 → Bool) : (sideWord A).length=(D+1)*3 := by
  rw [word_form,List.length_ofFn]

theorem input_len {D : Nat} (X : Lists D) : (input X).length=width D := by
  simp only [input,List.length_append,word_len,List.length_cons,List.length_nil,width]
  omega

def listSource (D : Nat) : Source (Lists D) := ⟨width D,input,input_len⟩

def pin (D : Nat) (s : Bool) (j : Fin (D+1)) (c : Fin 3) : Nat :=
  (if s then (D+1)*3 else 0)+j.val*3+c.val

def bit {D : Nat} (X : Lists D) (s : Bool) (j : Fin (D+1)) (c : Fin 3) := if s then X.2 j c else X.1 j c

theorem word_bit {D : Nat} (A : Fin (D+1) → Fin 3 → Bool) (j : Fin (D+1)) (c : Fin 3) :
    (sideWord A).getD (j.val*3+c.val) false=A j c := by
  rw [word_form,List.getD_eq_getElem _ _ (by simp; have := j.isLt; have := c.isLt; omega),List.getElem_ofFn]
  exact split_into A j c _

theorem pin_bound {D : Nat} (s : Bool) (j : Fin (D+1)) (c : Fin 3) : pin D s j c < 6*(D+1) := by
  have := j.isLt
  have := c.isLt
  cases s <;> simp [pin] <;> omega

theorem input_bit {D : Nat} (X : Lists D) (s : Bool) (j : Fin (D+1)) (c : Fin 3) :
    (input X).getD (pin D s j c) false=bit X s j c := by
  have ha := j.isLt
  have hb := c.isLt
  rw [input,List.getD_append _ _ _ _ (by rw [List.length_append,word_len,word_len]; have := pin_bound s j c; omega)]
  cases s
  · simp only [pin,bit,Bool.false_eq_true,ite_false,zero_add]
    rw [List.getD_append _ _ _ _ (by rw [word_len]; omega)]
    exact word_bit _ _ _
  · change (sideWord X.1++sideWord X.2).getD ((D+1)*3+j.val*3+c.val) false=X.2 j c
    rw [List.getD_append_right _ _ _ _ (by rw [word_len]; omega),word_len,Nat.add_assoc,Nat.add_sub_cancel_left]
    exact word_bit _ _ _

theorem input_const {D : Nat} (X : Lists D) (b : Bool) :
    (input X).getD (6*(D+1)+b.toNat) false=b := by
  have hL : (sideWord X.1++sideWord X.2).length=6*(D+1) := by rw [List.length_append,word_len,word_len]; omega
  rw [input,List.getD_append_right _ _ _ _ (by rw [hL]; omega),hL,Nat.add_sub_cancel_left]
  cases b <;> rfl

theorem has_raw {D : Nat} (s : Bool) (j : Fin (D+1)) (c : Fin 3) :
    Has (listSource D) [] (fun X => bit X s j c) :=
  ⟨pin D s j c,(pin_bound s j c).trans_le (by change _ ≤ _+2+0; omega),fun X => input_bit X s j c⟩

theorem has_constant {D : Nat} (b : Bool) : Has (listSource D) [] (fun _ => b) :=
  ⟨6*(D+1)+b.toNat,by change _ < 6*(D+1)+2+0; cases b <;> simp <;> omega,fun X => input_const X b⟩

theorem lit_tape (D : Nat) :
    ∃ G, Grow (listSource D).width [] G (9*(D+1)) ∧ Mono (listSource D).width G ∧
      ∀ j ≤ D,∀ c,Has (listSource D) G (vertexLit j c) := by
  obtain ⟨G,hG,hM,hVals⟩ := build_list (S:=listSource D) (mono_nil (listSource D).width)
    (listing (Fin (D+1)×PairColor)) (fun k => vertexLit k.1.val k.2) (fun _=>1) (by
      intro k _ H hPre hMono
      obtain ⟨J,hJ,hJM,hj⟩ := positive_bin true hMono (has_keep hPre (has_raw false k.1 k.2.1))
        (has_keep hPre (has_raw true k.1 k.2.2))
      refine ⟨J,hJ,hJM,has_congr hj (fun X => ?_)⟩
      unfold vertexLit
      rw [dite_eq_left k.1.isLt]
      rfl)
  refine ⟨G,?_,hM,?_⟩
  · simpa [listing_len,Fintype.card_prod,PairColor,Nat.mul_comm] using hG
  · intro j hj c
    exact hVals (⟨j,by omega⟩,c) (listing_mem _)

theorem circuit_upper {h D : Nat} (h₁ : 1 ≤ h) (h₂ : h ≤ D) (G : SimpleGraph (Point h D))
    (hg : ∀ a b,G.Adj a b  →  neighbor a b) (hb : borders G) :
    ∃ (C : Circuit) (tap : Bool → Fin (D+1) → Fin 3 → Nat),
      Monotone2 C ∧ ReadsBack (width D) C ∧ C.output < width D+C.size ∧
      (∀ X : Lists D,C.eval (input X)=true ↔ ∃ f,isGood G X f) ∧
      C.size ≤ 2000*(D+1)*(D-h+1)^2*(3*D+1)^(D-h) ∧
      (∀ s j c,tap s j c < width D+C.size) ∧
      ∀ X s j c,(C.wires (input X)).getD (tap s j c) false=true ↔
        ∃ f,isGood G X f ∧ f (pos h s j)=c := by
  obtain ⟨A,hA,hMA,hl⟩ := lit_tape D
  obtain ⟨B,hB,hMB,hmain,hT⟩ := (machine G).all_outputs (listSource D) vertexLit hMA
    (has_keep hA.chain (has_constant false)) (has_keep hA.chain (has_constant true)) D hl
  obtain ⟨o,ho,hev⟩ := hmain
  choose tap ht hT using hT
  refine ⟨⟨B,o⟩,fun s j c => tap j s c,hMB.2,hMB.1.2,ho,?_,?_,fun s j c => ht j s c,?_⟩
  · intro X
    change (Tape.exec B ((listSource D).input X)).getD o false=true ↔ _
    rw [hev X]
    exact (ordered_subs G h₁ h₂ hg hb X).1
  · have he := (grow_chain hA hB).size
    simp only [List.length_nil,zero_add] at he
    have hC := room_card h D
    let K := (D-h+1)^2*(3*D+1)^(D-h)
    have hk : 1 ≤ K := (show 0 < K by unfold K; positivity)
    have hc : Fintype.card (Room h D) ≤ 117*K := by simpa only [Nat.mul_assoc] using hC
    change B.length ≤ _
    calc
      _  ≤  9*(D+1)+17*(D+1)*Fintype.card (Room h D) := he
      _  ≤  9*((D+1)*K)+17*(D+1)*(117*K) := Nat.add_le_add
        (Nat.mul_le_mul_left 9 (by simpa using Nat.mul_le_mul_left (D+1) hk))
        (Nat.mul_le_mul_left _ hc)
      _ = 1998*((D+1)*K) := by ring
      _  ≤  _ := by
        have h := Nat.mul_le_mul_right ((D+1)*K) (by decide : 1998 ≤ 2000)
        simpa only [K,Nat.mul_assoc] using h
  · intro X s j c
    change (Tape.exec B ((listSource D).input X)).getD (tap j s c) false=true ↔ _
    rw [hT j s c X]
    exact (ordered_subs G h₁ h₂ hg hb X).2 j s c

def arc (C : Circuit) (n a b : Nat) :=
  ∃ j < C.size,b=n+j ∧ a∈(gateAt C j).inputs

def reaches (C : Circuit) (n a : Nat) := Relation.ReflTransGen (arc C n) a C.output

def observed (C : Circuit) (n : Nat) := (range (n+C.size)).filter (reaches C n)

theorem prefix_value {G H : List Gate} (pre : G<+:H) (w : List Bool) {i : Nat} (hi : i < w.length+G.length) :
    (Tape.exec H w).getD i false=(Tape.exec G w).getD i false := by
  obtain ⟨R,rfl⟩ := pre
  rw [Tape.exec_app]
  apply Tape.exec_keep
  rw [Tape.exec_len]
  exact hi

theorem val_gate (C : Circuit) (n : Nat) (rb : ReadsBack n C) (w : List Bool) (hw : w.length=n)
    (j : Nat) (hj : j < C.size) :
    (C.wires w).getD (n+j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map (fun i => (C.wires w).getD i false)) := by
  let g := C.gates[j]'hj
  let R := C.gates.take j
  have eG : gateAt C j=g := List.getD_eq_getElem _ _ hj
  have hR : R.length=j := by simp [R,Nat.min_eq_left (show j ≤ C.gates.length from hj.le)]
  have pre : R++[g]<+:C.gates := by
    change C.gates.take j++[C.gates[j]'hj]<+:C.gates
    rw [←List.take_succ_eq_append_getElem hj]
    exact C.gates.take_prefix _
  have preR : R<+:C.gates := (List.prefix_append _ [_]).trans pre
  change (Tape.exec C.gates w).getD (n+j) false = _
  rw [prefix_value pre w (by rw [hw,List.length_append,List.length_singleton,hR]; omega),eG]
  rw [show n+j=w.length+R.length by rw [hw,hR],Tape.exec_new]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact (prefix_value preR w (by rw [hw,hR]; exact rb j hj i (eG.symm ▸ hi))).symm

theorem dependency_eq (C : Circuit) (n : Nat) (rb : ReadsBack n C) (ho : C.output < n+C.size)
    (u v : List Bool) (hu : u.length=n) (hv : v.length=n)
    (he : ∀ i < n,reaches C n i  →  u.getD i false=v.getD i false) :
    C.eval u=C.eval v := by
  have hx (i : Nat) (hi : i < n+C.size) (hR : reaches C n i) :
      (C.wires u).getD i false=(C.wires v).getD i false := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases h : i < n
      · change (Tape.exec C.gates u).getD i false=(Tape.exec C.gates v).getD i false
        rw [Tape.exec_keep _ _ _ (hu.symm ▸ h),Tape.exec_keep _ _ _ (hv.symm ▸ h)]
        exact he i h hR
      · let j := i-n
        have hj : j < C.size := by unfold j; omega
        have e : i=n+j := by unfold j; omega
        rw [e,val_gate C n rb u hu j hj,val_gate C n rb v hv j hj]
        congr 1
        apply List.map_congr_left
        intro a ha
        have hh := rb j hj a ha
        exact ih a (by omega) (by omega) (Relation.ReflTransGen.head ⟨j,hj,e,ha⟩ hR)
  exact hx _ ho Relation.ReflTransGen.refl

theorem count_observed (C : Circuit) (n k : Nat) (hM : Monotone2 C) (ho : C.output < n+C.size)
    (hk : k ≤ n) (hr : ∀ i < k,reaches C n i) : k ≤ C.size+1 := by
  let Z := observed C n
  let V := Z.filter (fun a => n ≤ a)
  have hOut : C.output∈Z := Finset.mem_filter.mpr ⟨mem_range.mpr ho,Relation.ReflTransGen.refl⟩
  let ins (b : Nat) := (gateAt C (b-n)).inputs.toFinset
  have each (b : Nat) (hb : b∈V) : (ins b).card ≤ 2 := by
    obtain ⟨hZ,hn⟩ := Finset.mem_filter.mp hb
    have ha := Finset.mem_range.mp (Finset.mem_filter.mp hZ).1
    have hj : b-n < C.size := by omega
    have hOcc : gateAt C (b-n)∈C.gates := by
      unfold gateAt
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    exact (List.toFinset_card_le _).trans (hM _ hOcc).2
  have sub : Z.erase C.output⊆V.biUnion ins := by
    intro a ha
    obtain ⟨hne,hZ⟩ := Finset.mem_erase.mp ha
    rcases (Finset.mem_filter.mp hZ).2.cases_head with e | ⟨b,hb,hPath⟩
    · exact False.elim (hne e)
    obtain ⟨j,hj,rfl,hUse⟩ := hb
    have hPos : n+j-n=j := by omega
    refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_range.mpr (by omega),hPath⟩,by omega⟩,?_⟩
    simpa [ins,hPos] using hUse
  have he : (Z.erase C.output).card  ≤  2*V.card :=
    (Finset.card_le_card sub).trans ((Finset.card_biUnion_le).trans (by
      simpa [Finset.sum_const,Nat.mul_comm] using (Finset.sum_le_sum each)))
  have cardErase : (Z.erase C.output).card+1=Z.card := by rw [Finset.card_erase_of_mem hOut]; have := Finset.card_pos.mpr ⟨_,hOut⟩; omega
  have Vlim : V.card ≤ C.size := by
    rw [←Finset.card_range C.size]
    apply Finset.card_le_card_of_injOn (fun b => b-n)
    · intro b hb
      have hp := Finset.mem_filter.mp (show b∈V from hb)
      have hn := mem_range.mp (Finset.mem_filter.mp hp.1).1
      exact mem_range.mpr (show b-n < C.size by omega)
    · intro a ha b hb e
      have hA := (Finset.mem_filter.mp (show a∈V from ha)).2
      have hB := (Finset.mem_filter.mp (show b∈V from hb)).2
      change a-n=b-n at e
      omega
  have hV : (range k ∪ V)⊆Z := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · have ha' := mem_range.mp ha
      exact Finset.mem_filter.mpr ⟨mem_range.mpr (by omega),hr a ha'⟩
    · exact (Finset.mem_filter.mp ha).1
  have hd : Disjoint (range k) V := Finset.disjoint_left.mpr fun a ha hb => by
    have h := mem_range.mp ha
    have h' := (Finset.mem_filter.mp hb).2
    omega
  have lower := Finset.card_le_card hV
  rw [Finset.card_union_of_disjoint hd,Finset.card_range] at lower
  omega

def singletonInput {h D : Nat} (f : Point h D → Fin 3) : Lists D :=
  (fun j c => decide (f (pos h false j)=c),fun j c => decide (f (pos h true j)=c))

def silence {D : Nat} (x : Lists D) (s : Bool) (j : Fin (D+1)) (c : Fin 3) : Lists D :=
  if s then (x.1,fun a b => if a=j ∧ b=c then false else x.2 a b)
  else (fun a b => if a=j ∧ b=c then false else x.1 a b,x.2)

theorem other_bit {D : Nat} (x : Lists D) (s t : Bool) (j i : Fin (D+1)) (c d : Fin 3)
    (h : pin D t i d≠pin D s j c) : bit (silence x s j c) t i d=bit x t i d := by
  have he : s=t  →  ¬ (i=j ∧ d=c) := by
    intro ht
    subst t
    rintro ⟨rfl,rfl⟩
    exact h rfl
  cases s <;> cases t <;> first | rfl | simp only [silence,bit,Bool.false_eq_true,ite_false,ite_true,ite_eq_right (he rfl)]

theorem locate_pin (D p : Nat) (hp : p < 6*(D+1)) :
    ∃ (s : Bool) (j : Fin (D+1)) (c : Fin 3),p=pin D s j c := by
  let k := (D+1)*3
  by_cases h : p < k
  · refine ⟨false,⟨p/3,by unfold k at h; omega⟩,⟨p % 3,Nat.mod_lt _ (by decide)⟩,?_⟩
    simp [pin]
    have e := Nat.mod_add_div p 3
    omega
  · have hP : p-k < k := by unfold k at *; omega
    refine ⟨true,⟨(p-k)/3,by unfold k at hP; omega⟩,⟨(p-k) % 3,Nat.mod_lt _ (by decide)⟩,?_⟩
    change p=k+(p-k)/3*3+(p-k) % 3
    have e := Nat.mod_add_div (p-k) 3
    omega

theorem silence_input {D p : Nat} (X : Lists D) (s : Bool) (j : Fin (D+1)) (c : Fin 3)
    (hi : p < width D) (hn : p≠pin D s j c) :
    (input X).getD p false=(input (silence X s j c)).getD p false := by
  by_cases h : p < 6*(D+1)
  · obtain ⟨t,a,d,rfl⟩ := locate_pin D p h
    rw [input_bit,input_bit,other_bit _ _ _ _ _ _ _ hn]
  · unfold width at hi
    rcases (show p=6*(D+1) ∨ p=6*(D+1)+1 by omega) with rfl | rfl
    · exact (input_const X false).trans (input_const (silence X s j c) false).symm
    · exact (input_const X true).trans (input_const (silence X s j c) true).symm

def chess {h D : Nat} (v : Point h D) (c : Fin 3) (a : Point h D) : Fin 3 :=
  if (v.1.val+v.2.val) % 2 = (a.1.val+a.2.val) % 2 then c else ⟨(c.val+1) % 3,by omega⟩

theorem chess_proper {h D : Nat} (G : SimpleGraph (Point h D))
    (hg : ∀ a b,G.Adj a b  →  neighbor a b) (v : Point h D) (c : Fin 3) : coloring G (chess v c) := by
  intro a b hb
  have he := hg a b hb
  have hn : (a.1.val+a.2.val) % 2 ≠ (b.1.val+b.2.val) % 2 := by
    rcases he with ⟨e,h|h⟩ | ⟨e,h|h⟩
    · have ex := congrArg Fin.val e
      omega
    · have ex := congrArg Fin.val e
      omega
    · have ex := congrArg Fin.val e
      omega
    · have ex := congrArg Fin.val e
      omega
  unfold chess
  split <;> split <;> rename_i ea eb
  · exact False.elim (hn (ea.symm.trans eb))
  · intro e
    have he := congrArg Fin.val e
    have := c.isLt
    change c.val=(c.val+1) % 3 at he
    omega
  · intro e
    have he := congrArg Fin.val e
    have := c.isLt
    change (c.val+1) % 3=c.val at he
    omega
  · omega

theorem circuit_lower {h D : Nat} (G : SimpleGraph (Point h D))
    (hg : ∀ a b,G.Adj a b  →  neighbor a b) (C : Circuit)
    (hm : Monotone2 C) (rb : ReadsBack (width D) C) (ho : C.output < width D+C.size)
    (solves : ∀ X : Lists D,C.eval (input X)=true ↔ ∃ f,isGood G X f) :
    6*(D+1) ≤ C.size+1 := by
  apply count_observed C (width D) (6*(D+1)) hm ho (by simp [width])
  intro p hp
  obtain ⟨s,j,c,rfl⟩ := locate_pin D p hp
  let f := chess (pos h s j) c
  let X := singletonInput f
  let Y := silence X s j c
  have hF : isGood G X f := ⟨chess_proper G hg _ _,by intro i; simp [X,singletonInput]⟩
  have hY : ¬ ∃ f',isGood G Y f' := by
    rintro ⟨v,hv⟩
    have hj := hv.2 j
    have e : f (pos h s j)=c := by simp [f,chess]
    cases s
    · have e' : f (pos h false j)=c := e
      change (if j=j ∧ v (pos h false j)=c then false else decide (f (pos h false j)=v (pos h false j)))=true ∧ _ at hj
      by_cases hz : v (pos h false j)=c
      · simp [hz] at hj
      · simp [hz,Ne.symm hz,e'] at hj
    · have e' : f (pos h true j)=c := e
      change _ ∧ (if j=j ∧ v (pos h true j)=c then false else decide (f (pos h true j)=v (pos h true j)))=true at hj
      by_cases hz : v (pos h true j)=c
      · simp [hz] at hj
      · simp [hz,Ne.symm hz,e'] at hj
  by_contra hn
  have e := dependency_eq C (width D) rb ho (input X) (input Y) (input_len X) (input_len Y)
    (fun i hi ha => silence_input X s j c hi (fun e => hn (e ▸ ha)))
  exact hY ((solves Y).mp (e ▸ (solves X).mpr ⟨f,hF⟩))

end

end PEqualNP.Outside.L_lib_2216_aux

theorem PEqualNP.Outside.L_lib_2216 :
    ∀ h D : Nat, 1 ≤ h → h ≤ D →
  let g := D-h
  let I := Fin (h+1)
  let J := Fin (D+1)
  let V := I × J
  let adj := fun (a b : V) =>
    (a.1 = b.1 ∧ (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val)) ∨
    (a.2 = b.2 ∧ (a.1.val+1 = b.1.val ∨ b.1.val+1 = a.1.val))
  let pos := fun (s : Bool) (j : J) => ((if s then Fin.last h else (0 : I)), j)
  let sideWord := fun (A : J → Fin 3 → Bool) =>
    (List.ofFn (fun j : J => List.ofFn (A j))).flatten
  let inputs := 6*(D+1)+2
  ∀ G : SimpleGraph V, (∀ a b, G.Adj a b → adj a b) →
    (∀ (s : Bool) (j : Fin D), G.Adj (pos s j.castSucc) (pos s j.succ)) →
    let good := fun (A B : J → Fin 3 → Bool) (f : V → Fin 3) =>
      (∀ a b, G.Adj a b → f a ≠ f b) ∧ ∀ j : J,
        A j (f (pos false j)) = true ∧ B j (f (pos true j)) = true
    let ws := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (A B : J → Fin 3 → Bool) =>
      C.wires (sideWord A ++ sideWord B ++ [false,true])
    let solves := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      ∀ A B : J → Fin 3 → Bool, (ws C A B).getD C.output false = true ↔ ∃ f, good A B f
    let legal := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.output < inputs+C.size
    (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Bool → J → Fin 3 → Nat),
      legal C ∧ solves C ∧ C.size ≤ 2000*(D+1)*(g+1)^2*(3*D+1)^g ∧
      (∀ s j c, tap s j c < inputs+C.size) ∧
      ∀ (A B : J → Fin 3 → Bool) s j c,
        (ws C A B).getD (tap s j c) false = true ↔ ∃ f, good A B f ∧ f (pos s j) = c) ∧
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, legal C → solves C → 6*(D+1) ≤ C.size+1 := by
  intro h D h₁ h₂ gap I J V adj pos sideWord inputs G hG hb good ws solves legal
  exact open PEqualNP.Outside.L_lib_2216_aux in by
    have hGraph : ∀ a b,G.Adj a b → neighbor a b := hG
    have hSides : borders G := hb
    obtain ⟨C,tap,hM,hr,ho,hs,hB,hT,hV⟩ := circuit_upper h₁ h₂ G hGraph hSides
    refine ⟨⟨C,tap,⟨hM,hr,ho⟩,fun A B => hs (A,B),hB,hT,fun A B s j c => hV (A,B) s j c⟩,?_⟩
    intro E hv he
    exact circuit_lower G hGraph E hv.1 hv.2.1 hv.2.2 (fun X => he X.1 X.2)

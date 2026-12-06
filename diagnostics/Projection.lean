import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_25876_aux
abbrev R := Fin 53
abbrev J := Fin 3
abbrev P := R × J
abbrev V := Fin 37
abbrev K := Fin 8
abbrev Q := Fin 256
abbrev Chart := Nat × Nat × Nat
def mix (a : J → Bool) : Prop := ∃ i j, a i ≠ a j
def raw : List (List Nat) := [[0,2,4],[7,8,11],[12,5,15],[17,12,18],[21,23,24],[26,29,30],[18,32,34],[11,35,4],[2,8,4],[36,38,40],[1,40,32],[43,34,45],[19,14,46],[48,46,30],[50,52,20],[12,41,54],[4,12,55],[57,14,58],[25,45,3],[39,5,61],[33,4,47],[16,47,63],[49,11,64],[29,16,37],[63,0,67],[2,11,45],[62,28,56],[10,6,30],[37,14,1],[4,42,58],[17,52,66],[38,27,56],[68,13,58],[49,69,36],[56,40,15],[60,71,73],[45,24,71],[25,56,19],[63,31,18],[42,60,7],[66,60,47],[49,12,15],[35,47,58],[33,11,72],[65,24,6],[65,10,50],[15,73,50],[57,36,6],[46,44,30],[23,51,65],[19,48,34],[57,49,30],[12,34,53]]
def literal (p : P) : Nat := (raw.getD p.1.val []).getD p.2.val 0
def vOf (p : P) : V := ⟨literal p / 2 % 37,Nat.mod_lt _ (by decide)⟩
def sgn (p : P) := literal p % 2 == 1
structure Project (n : Nat) where
  dst : Fin n → R
  src : Fin n → J → Fin n
  tag : Fin n → V
  compatible : ∀ c j, tag (src c j) = vOf (dst c,j)
  used : ∀ x, ∃ c j, src c j = x
  bad : ∀ B : Fin n → Bool, ¬ ∀ c, mix (fun j => B (src c j) != sgn (dst c,j))

def naeL (F : List (List Nat)) (A : Nat → Bool) (c : Nat) : Prop :=
  ∃ p : Nat, p < (F.getD c []).length ∧ ∃ q : Nat, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
def bad (F : List (List Nat)) := ¬ ∃ A : Nat → Bool, ∀ c : Nat, c < F.length → naeL F A c
def img (f : Nat → Nat) (l : Nat) := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
def onto (Cp F : List (List Nat)) (f : Nat → Nat) :=
  ∀ c : Nat, c < Cp.length → ∃ d : Nat, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
def sq (F : List (List Nat)) :=
  (∀ c : Nat, c < F.length → ∀ p : Nat, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : Nat, v < F.length → ∃ c : Nat, c < F.length ∧ ∃ p : Nat, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)

theorem getMap {α β : Type} (l : List α) (g : α → β) (i : Nat) (d : α) (b : β) (h : i < l.length) :
    (l.map g).getD i b = g (l.getD i d) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (by simpa using h)

theorem signNorm (x : Bool) (f : Nat → Nat) (l : Nat) :
    ((x != (f (l / 2) % 2 == 1)) != (l % 2 == 1)) = (x != (img f l % 2 == 1)) := by
  have k : f (l/2) % 2 = 0 ∨ f (l/2) % 2 = 1 := by omega
  have s : l % 2 = 0 ∨ l % 2 = 1 := by omega
  have eq : img f l % 2 = (f (l/2) % 2 + l % 2) % 2 := by unfold img; omega
  rw [eq]
  rcases k with k|k <;> rcases s with s|s <;> cases x <;> simp [k,s]

set_option maxRecDepth 10000 in
theorem tripleLen : ∀ d : R, (raw.getD d.val []).length = 3 := by decide

theorem physical (cp : List (List Nat)) (f : Nat → Nat) (hsq : sq cp) (hbad : bad cp)
    (ho : onto cp raw f) : Nonempty (Project cp.length) := by
  classical
  have hd (c : Fin cp.length) : ∃ d : R, (cp.getD c.val []).map (img f) = raw.getD d.val [] := by
    obtain ⟨r,hr,he⟩ := ho c.val c.isLt
    exact ⟨⟨r,hr⟩,he⟩
  choose dst hdst using hd
  have len (c : Fin cp.length) : (cp.getD c.val []).length = 3 := by
    have h := congrArg List.length (hdst c)
    simpa only [List.length_map,tripleLen] using h
  have inrow (c : Fin cp.length) (j : J) : j.val < (cp.getD c.val []).length := by
    rw [len]
    exact j.isLt
  let lit := fun (c : Fin cp.length) (j : J) => (cp.getD c.val []).getD j.val 0
  have small (c : Fin cp.length) (j : J) : lit c j / 2 < cp.length := hsq.1 _ c.isLt _ (inrow c j)
  let src := fun c j => (⟨lit c j / 2,small c j⟩ : Fin cp.length)
  let tag := fun w : Fin cp.length => (⟨f w.val / 2 % 37,Nat.mod_lt _ (by decide)⟩ : V)
  have mapped (c : Fin cp.length) (j : J) : img f (lit c j) = literal (dst c,j) := by
    have hh := congrArg (fun l : List Nat => l.getD j.val 0) (hdst c)
    change ((cp.getD c.val []).map (img f)).getD j.val 0 = _ at hh
    exact (getMap (cp.getD c.val []) (img f) j.val 0 0 (inrow c j)).symm.trans hh
  refine ⟨⟨dst,src,tag,?_,?_,?_⟩⟩
  · intro c j
    apply Fin.ext
    change (f (lit c j / 2) / 2) % 37 = (literal (dst c,j) / 2) % 37
    rw [← mapped]
    unfold img
    omega
  · intro w
    obtain ⟨c,hc,p,hp,he⟩ := hsq.2 w.val w.isLt
    let i : Fin cp.length := ⟨c,hc⟩
    have hpi : p < 3 := hp.trans_le (len i).le
    exact ⟨i,⟨p,hpi⟩,Fin.ext he⟩
  · intro B h
    apply hbad
    let A := fun w : Nat => if hw : w < cp.length then B ⟨w,hw⟩ != (f w % 2 == 1) else false
    refine ⟨A,?_⟩
    have eq (c : Fin cp.length) (j : J) :
        (A (lit c j / 2) != (lit c j % 2 == 1)) = (B (src c j) != sgn (dst c,j)) := by
      dsimp only [A]
      rw [dif_pos (small c j)]
      change ((B (src c j) != (f (lit c j / 2) % 2 == 1)) != (lit c j % 2 == 1)) = _
      rw [signNorm,mapped]
      rfl
    intro i hi
    let c : Fin cp.length := ⟨i,hi⟩
    obtain ⟨a,b,ne⟩ := h c
    refine ⟨a.val,inrow c a,b.val,inrow c b,?_⟩
    change (A (lit c a / 2) != (lit c a % 2 == 1)) ≠ (A (lit c b / 2) != (lit c b % 2 == 1))
    simpa only [eq] using ne

end PEqualNP.Outside.L_lib_25876_aux

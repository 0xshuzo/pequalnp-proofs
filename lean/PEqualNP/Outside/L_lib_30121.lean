import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30121

def baseN : List (List ℕ) :=
  [[3, 8], [4, 10], [1, 9], [1, 4], [5, 6], [6, 7],
   [7, 11], [0, 13], [2, 3], [1, 3], [4, 5], [7, 12],
   [0, 7], [0, 3]]

def GraphOK (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 14 →
    (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧
    3 ≤ (M.getD v []).toFinset.card

def ExtraOK (M : List (List ℕ)) (e : ℕ → ℕ) : Prop :=
  ∀ v : ℕ, v < 14 →
    e v ∈ M.getD v [] ∧
    e v < 14 ∧
    e v ≠ v ∧
    e v ∉ baseN.getD v []

def Walks (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ,
      p (i + 1) ∈ M.getD (p i) [] ∧
      q (i + 1) ∈ M.getD (q i) []) ∧
    (∀ i j : ℕ, p i ≠ q j)

theorem base_card (v : ℕ) (hv : v < 14) :
    (baseN.getD v []).toFinset.card = 2 := by
  interval_cases v <;> decide

theorem extra_exists {M : List (List ℕ)}
    (hM : GraphOK M) (v : ℕ) (hv : v < 14) :
    ∃ w : ℕ, w ∈ M.getD v [] ∧
      w < 14 ∧ w ≠ v ∧ w ∉ baseN.getD v [] := by
  classical
  by_contra hn
  have hsub :
      (M.getD v []).toFinset ⊆ (baseN.getD v []).toFinset := by
    intro w hw
    have hm : w ∈ M.getD v [] := by simpa using hw
    have hb := (hM v hv).2.1 w hm
    by_contra hnot
    have hnot' : w ∉ baseN.getD v [] := by
      simpa using hnot
    exact hn ⟨w, hm, hb.1, hb.2, hnot'⟩
  have hle := Finset.card_le_card hsub
  have hc := base_card v hv
  have hmin := (hM v hv).2.2
  omega

theorem choose_extra {M : List (List ℕ)}
    (hM : GraphOK M) : ∃ e : ℕ → ℕ, ExtraOK M e := by
  classical
  have h : ∀ v : ℕ, ∃ w : ℕ, v < 14 →
      w ∈ M.getD v [] ∧ w < 14 ∧
      w ≠ v ∧ w ∉ baseN.getD v [] := by
    intro v
    by_cases hv : v < 14
    · obtain ⟨w, hw⟩ := extra_exists hM v hv
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose e he using h
  exact ⟨e, he⟩

def color (m v : ℕ) : Bool := m.testBit v

def seq (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => s
  | i + 1 => f (seq f s i)

theorem paths_of_good (M : List (List ℕ)) (m : ℕ)
    (h1 : color m 1 = true)
    (h2 : color m 2 = false)
    (hg : ∀ v : ℕ, v < 14 → ∃ w : ℕ,
      w ∈ M.getD v [] ∧ w < 14 ∧
      color m w = color m v) :
    Walks M := by
  classical
  have h : ∀ v : ℕ, ∃ w : ℕ, v < 14 →
      w ∈ M.getD v [] ∧ w < 14 ∧
      color m w = color m v := by
    intro v
    by_cases hv : v < 14
    · obtain ⟨w, hw⟩ := hg v hv
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose f hf using h
  have hs : ∀ s : ℕ, s < 14 → ∀ i : ℕ,
      seq f s i < 14 ∧ color m (seq f s i) = color m s := by
    intro s hs i
    induction i with
    | zero =>
      exact ⟨hs, rfl⟩
    | succ i ih =>
      have hh := hf (seq f s i) ih.1
      exact ⟨hh.2.1, hh.2.2.trans ih.2⟩
  refine ⟨seq f 1, seq f 2, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨(hf _ (hs 1 (by decide) i).1).1,
      (hf _ (hs 2 (by decide) i).1).1⟩
  · intro i j hij
    have hp : color m (seq f 1 i) = true :=
      (hs 1 (by decide) i).2.trans h1
    have hq : color m (seq f 2 j) = false :=
      (hs 2 (by decide) j).2.trans h2
    have he := congrArg (color m) hij
    exact (by decide : true ≠ false) (hp.symm.trans (he.trans hq))

abbrev Lit := ℕ × ℕ × Bool

def LitTrue (e : ℕ → ℕ) (l : Lit) : Prop :=
  if l.2.2 = true then e l.1 = l.2.1 else e l.1 ≠ l.2.1

def flip (l : Lit) : Lit :=
  (l.1, l.2.1, !l.2.2)

def Sat (e : ℕ → ℕ) (c : List Lit) : Prop :=
  ∃ l ∈ c, LitTrue e l

def AllTrue (e : ℕ → ℕ) (u : List Lit) : Prop :=
  ∀ l ∈ u, LitTrue e l

theorem flip_incompatible {e : ℕ → ℕ} {x : Lit}
    (h : LitTrue e x) (hn : LitTrue e (flip x)) : False := by
  rcases x with ⟨v,w,b⟩
  cases b <;> simp_all [LitTrue, flip]

theorem neg_sat {e : ℕ → ℕ} {c : List Lit}
    (hn : ¬ Sat e c) : AllTrue e (c.map flip) := by
  classical
  intro l hl
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  have h : ¬ LitTrue e x := fun hh => hn ⟨x,hx,hh⟩
  rcases x with ⟨v,w,b⟩
  cases b <;> simpa [LitTrue, flip] using h

theorem propagate {e : ℕ → ℕ} {c u : List Lit}
    (x : Lit)
    (hc : Sat e c)
    (hu : AllTrue e u)
    (hcheck :
      c.all (fun y => decide (y = x ∨ flip y ∈ u)) = true) :
    AllTrue e (x :: u) := by
  have hx : LitTrue e x := by
    obtain ⟨y,hy,hytrue⟩ := hc
    have hh : y = x ∨ flip y ∈ u :=
      of_decide_eq_true (List.all_eq_true.mp hcheck y hy)
    rcases hh with h | h
    · exact h ▸ hytrue
    · exact (flip_incompatible hytrue (hu _ h)).elim
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · simpa only [h] using hx
  · exact hu _ h

theorem conflict {e : ℕ → ℕ} {c u : List Lit}
    (hc : Sat e c)
    (hu : AllTrue e u)
    (hcheck : c.all (fun y => decide (flip y ∈ u)) = true) :
    False := by
  obtain ⟨y,hy,hytrue⟩ := hc
  have hh : flip y ∈ u :=
    of_decide_eq_true (List.all_eq_true.mp hcheck y hy)
  exact flip_incompatible hytrue (hu _ hh)

def choices (v : ℕ) : List ℕ :=
  (List.range 14).filter
    (fun w => decide (w ≠ v ∧ w ∉ baseN.getD v []))

def row (v : ℕ) : List Lit :=
  (choices v).map (fun w => (v,w,true))

def maskClause (m : ℕ) : List Lit :=
  (List.range 14).flatMap fun v =>
    if (baseN.getD v []).any
        (fun w => color m w == color m v) = true then []
    else
      ((choices v).filter
        (fun w => decide (color m w ≠ color m v))).map
          (fun w => (v,w,true))

theorem choice_mem {M : List (List ℕ)} {e : ℕ → ℕ}
    (he : ExtraOK M e) (v : ℕ) (hv : v < 14) :
    e v ∈ choices v := by
  have hh := he v hv
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hh.2.1, ?_⟩
  simpa using And.intro hh.2.2.1 hh.2.2.2

theorem row_sat {M : List (List ℕ)} {e : ℕ → ℕ}
    (he : ExtraOK M e) (v : ℕ) (hv : v < 14) :
    Sat e (row v) := by
  refine ⟨(v,e v,true), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨e v,choice_mem he v hv,rfl⟩
  · simp [LitTrue]

theorem pair_sat (e : ℕ → ℕ) (v w z : ℕ) (hwz : w ≠ z) :
    Sat e [(v,w,false),(v,z,false)] := by
  by_cases h : e v = w
  · refine ⟨(v,z,false), by simp, ?_⟩
    simpa [LitTrue,h] using hwz
  · exact ⟨(v,w,false), by simp, by simpa [LitTrue] using h⟩

theorem mask_sat {M : List (List ℕ)} {e : ℕ → ℕ}
    (hM : GraphOK M) (he : ExtraOK M e)
    (hn : ¬ Walks M) (m : ℕ)
    (h1 : color m 1 = true)
    (h2 : color m 2 = false) :
    Sat e (maskClause m) := by
  classical
  apply Classical.byContradiction
  intro hnmask
  apply hn
  refine paths_of_good M m h1 h2 ?_
  intro v hv
  by_cases hb :
      (baseN.getD v []).any
        (fun w => color m w == color m v) = true
  · obtain ⟨w,hw,hcol⟩ := List.any_eq_true.mp hb
    have hm := (hM v hv).1 w hw
    exact ⟨w,hm,((hM v hv).2.1 w hm).1,by simpa using hcol⟩
  · refine ⟨e v,(he v hv).1,(he v hv).2.1,?_⟩
    by_contra hne
    apply hnmask
    refine ⟨(v,e v,true), ?_, by simp [LitTrue]⟩
    apply List.mem_flatMap.mpr
    refine ⟨v,List.mem_range.mpr hv,?_⟩
    have hmem : e v ∈
        (choices v).filter
          (fun w => decide (color m w ≠ color m v)) := by
      exact List.mem_filter.mpr
        ⟨choice_mem he v hv,by simpa using hne⟩
    have hmap : (v,e v,true) ∈
        ((choices v).filter
          (fun w => decide (color m w ≠ color m v))).map
            (fun w => (v,w,true)) :=
      List.mem_map.mpr ⟨e v,hmem,rfl⟩
    simpa only [if_neg hb] using hmap

def c1 : List Lit := [(0,1,false),(0,2,false)]
def c2 : List Lit := [(0,1,false),(0,4,false)]
def c6 : List Lit := [(0,1,false),(0,9,false)]
def c11 : List Lit := [(0,2,false),(0,4,false)]
def c13 : List Lit := [(0,2,false),(0,6,false)]
def c17 : List Lit := [(0,2,false),(0,11,false)]
def c18 : List Lit := [(0,2,false),(0,12,false)]
def c19 : List Lit := [(0,2,false),(0,13,false)]
def c20 : List Lit := [(0,4,false),(0,5,false)]
def c21 : List Lit := [(0,4,false),(0,6,false)]
def c22 : List Lit := [(0,4,false),(0,7,false)]
def c23 : List Lit := [(0,4,false),(0,9,false)]
def c24 : List Lit := [(0,4,false),(0,10,false)]
def c25 : List Lit := [(0,4,false),(0,11,false)]
def c26 : List Lit := [(0,4,false),(0,12,false)]
def c27 : List Lit := [(0,4,false),(0,13,false)]
def c28 : List Lit := [(0,5,false),(0,6,false)]
def c32 : List Lit := [(0,5,false),(0,11,false)]
def c33 : List Lit := [(0,5,false),(0,12,false)]
def c35 : List Lit := [(0,6,false),(0,7,false)]
def c36 : List Lit := [(0,6,false),(0,9,false)]
def c37 : List Lit := [(0,6,false),(0,10,false)]
def c40 : List Lit := [(0,6,false),(0,13,false)]
def c43 : List Lit := [(0,7,false),(0,11,false)]
def c44 : List Lit := [(0,7,false),(0,12,false)]
def c47 : List Lit := [(0,9,false),(0,11,false)]
def c48 : List Lit := [(0,9,false),(0,12,false)]
def c49 : List Lit := [(0,9,false),(0,13,false)]
def c50 : List Lit := [(0,10,false),(0,11,false)]
def c51 : List Lit := [(0,10,false),(0,12,false)]
def c54 : List Lit := [(0,11,false),(0,13,false)]
def c55 : List Lit := [(0,12,false),(0,13,false)]
def c113 : List Lit := [(2,0,false),(2,3,false)]
def c115 : List Lit := [(2,0,false),(2,5,false)]
def c117 : List Lit := [(2,0,false),(2,7,false)]
def c119 : List Lit := [(2,0,false),(2,10,false)]
def c122 : List Lit := [(2,0,false),(2,13,false)]
def c123 : List Lit := [(2,3,false),(2,4,false)]
def c124 : List Lit := [(2,3,false),(2,5,false)]
def c125 : List Lit := [(2,3,false),(2,6,false)]
def c127 : List Lit := [(2,3,false),(2,8,false)]
def c128 : List Lit := [(2,3,false),(2,10,false)]
def c129 : List Lit := [(2,3,false),(2,11,false)]
def c130 : List Lit := [(2,3,false),(2,12,false)]
def c132 : List Lit := [(2,4,false),(2,5,false)]
def c134 : List Lit := [(2,4,false),(2,7,false)]
def c136 : List Lit := [(2,4,false),(2,10,false)]
def c139 : List Lit := [(2,4,false),(2,13,false)]
def c140 : List Lit := [(2,5,false),(2,6,false)]
def c141 : List Lit := [(2,5,false),(2,7,false)]
def c142 : List Lit := [(2,5,false),(2,8,false)]
def c144 : List Lit := [(2,5,false),(2,11,false)]
def c145 : List Lit := [(2,5,false),(2,12,false)]
def c146 : List Lit := [(2,5,false),(2,13,false)]
def c147 : List Lit := [(2,6,false),(2,7,false)]
def c149 : List Lit := [(2,6,false),(2,10,false)]
def c152 : List Lit := [(2,6,false),(2,13,false)]
def c153 : List Lit := [(2,7,false),(2,8,false)]
def c154 : List Lit := [(2,7,false),(2,10,false)]
def c155 : List Lit := [(2,7,false),(2,11,false)]
def c156 : List Lit := [(2,7,false),(2,12,false)]
def c158 : List Lit := [(2,8,false),(2,10,false)]
def c161 : List Lit := [(2,8,false),(2,13,false)]
def c162 : List Lit := [(2,10,false),(2,11,false)]
def c163 : List Lit := [(2,10,false),(2,12,false)]
def c164 : List Lit := [(2,10,false),(2,13,false)]
def c166 : List Lit := [(2,11,false),(2,13,false)]
def c167 : List Lit := [(2,12,false),(2,13,false)]
def c170 : List Lit := [(3,0,false),(3,5,false)]
def c171 : List Lit := [(3,0,false),(3,6,false)]
def c172 : List Lit := [(3,0,false),(3,7,false)]
def c175 : List Lit := [(3,0,false),(3,10,false)]
def c176 : List Lit := [(3,0,false),(3,11,false)]
def c177 : List Lit := [(3,0,false),(3,12,false)]
def c178 : List Lit := [(3,0,false),(3,13,false)]
def c188 : List Lit := [(3,5,false),(3,6,false)]
def c190 : List Lit := [(3,5,false),(3,8,false)]
def c191 : List Lit := [(3,5,false),(3,9,false)]
def c192 : List Lit := [(3,5,false),(3,10,false)]
def c193 : List Lit := [(3,5,false),(3,11,false)]
def c194 : List Lit := [(3,5,false),(3,12,false)]
def c196 : List Lit := [(3,6,false),(3,7,false)]
def c197 : List Lit := [(3,6,false),(3,8,false)]
def c199 : List Lit := [(3,6,false),(3,10,false)]
def c202 : List Lit := [(3,6,false),(3,13,false)]
def c203 : List Lit := [(3,7,false),(3,8,false)]
def c204 : List Lit := [(3,7,false),(3,9,false)]
def c205 : List Lit := [(3,7,false),(3,10,false)]
def c206 : List Lit := [(3,7,false),(3,11,false)]
def c207 : List Lit := [(3,7,false),(3,12,false)]
def c210 : List Lit := [(3,8,false),(3,10,false)]
def c211 : List Lit := [(3,8,false),(3,11,false)]
def c212 : List Lit := [(3,8,false),(3,12,false)]
def c213 : List Lit := [(3,8,false),(3,13,false)]
def c214 : List Lit := [(3,9,false),(3,10,false)]
def c217 : List Lit := [(3,9,false),(3,13,false)]
def c218 : List Lit := [(3,10,false),(3,11,false)]
def c219 : List Lit := [(3,10,false),(3,12,false)]
def c220 : List Lit := [(3,10,false),(3,13,false)]
def c222 : List Lit := [(3,11,false),(3,13,false)]
def c223 : List Lit := [(3,12,false),(3,13,false)]
def c225 : List Lit := [(4,0,false),(4,1,false)]
def c228 : List Lit := [(4,0,false),(4,7,false)]
def c231 : List Lit := [(4,0,false),(4,10,false)]
def c232 : List Lit := [(4,0,false),(4,11,false)]
def c233 : List Lit := [(4,0,false),(4,12,false)]
def c234 : List Lit := [(4,0,false),(4,13,false)]
def c235 : List Lit := [(4,1,false),(4,2,false)]
def c236 : List Lit := [(4,1,false),(4,3,false)]
def c237 : List Lit := [(4,1,false),(4,7,false)]
def c238 : List Lit := [(4,1,false),(4,8,false)]
def c239 : List Lit := [(4,1,false),(4,9,false)]
def c240 : List Lit := [(4,1,false),(4,10,false)]
def c241 : List Lit := [(4,1,false),(4,11,false)]
def c242 : List Lit := [(4,1,false),(4,12,false)]
def c243 : List Lit := [(4,1,false),(4,13,false)]
def c245 : List Lit := [(4,2,false),(4,7,false)]
def c248 : List Lit := [(4,2,false),(4,10,false)]
def c249 : List Lit := [(4,2,false),(4,11,false)]
def c250 : List Lit := [(4,2,false),(4,12,false)]
def c251 : List Lit := [(4,2,false),(4,13,false)]
def c252 : List Lit := [(4,3,false),(4,7,false)]
def c255 : List Lit := [(4,3,false),(4,10,false)]
def c256 : List Lit := [(4,3,false),(4,11,false)]
def c257 : List Lit := [(4,3,false),(4,12,false)]
def c258 : List Lit := [(4,3,false),(4,13,false)]
def c259 : List Lit := [(4,7,false),(4,8,false)]
def c260 : List Lit := [(4,7,false),(4,9,false)]
def c261 : List Lit := [(4,7,false),(4,10,false)]
def c262 : List Lit := [(4,7,false),(4,11,false)]
def c263 : List Lit := [(4,7,false),(4,12,false)]
def c264 : List Lit := [(4,7,false),(4,13,false)]
def c266 : List Lit := [(4,8,false),(4,10,false)]
def c267 : List Lit := [(4,8,false),(4,11,false)]
def c268 : List Lit := [(4,8,false),(4,12,false)]
def c269 : List Lit := [(4,8,false),(4,13,false)]
def c270 : List Lit := [(4,9,false),(4,10,false)]
def c271 : List Lit := [(4,9,false),(4,11,false)]
def c272 : List Lit := [(4,9,false),(4,12,false)]
def c273 : List Lit := [(4,9,false),(4,13,false)]
def c274 : List Lit := [(4,10,false),(4,11,false)]
def c275 : List Lit := [(4,10,false),(4,12,false)]
def c276 : List Lit := [(4,10,false),(4,13,false)]
def c277 : List Lit := [(4,11,false),(4,12,false)]
def c278 : List Lit := [(4,11,false),(4,13,false)]
def c279 : List Lit := [(4,12,false),(4,13,false)]
def c281 : List Lit := [(5,0,false),(5,1,false)]
def c284 : List Lit := [(5,0,false),(5,4,false)]
def c291 : List Lit := [(5,1,false),(5,2,false)]
def c292 : List Lit := [(5,1,false),(5,3,false)]
def c294 : List Lit := [(5,1,false),(5,8,false)]
def c295 : List Lit := [(5,1,false),(5,9,false)]
def c296 : List Lit := [(5,1,false),(5,10,false)]
def c297 : List Lit := [(5,1,false),(5,11,false)]
def c298 : List Lit := [(5,1,false),(5,12,false)]
def c299 : List Lit := [(5,1,false),(5,13,false)]
def c301 : List Lit := [(5,2,false),(5,4,false)]
def c308 : List Lit := [(5,3,false),(5,4,false)]
def c312 : List Lit := [(5,3,false),(5,11,false)]
def c313 : List Lit := [(5,3,false),(5,12,false)]
def c314 : List Lit := [(5,3,false),(5,13,false)]
def c315 : List Lit := [(5,4,false),(5,8,false)]
def c316 : List Lit := [(5,4,false),(5,9,false)]
def c317 : List Lit := [(5,4,false),(5,10,false)]
def c318 : List Lit := [(5,4,false),(5,11,false)]
def c319 : List Lit := [(5,4,false),(5,12,false)]
def c320 : List Lit := [(5,4,false),(5,13,false)]
def c334 : List Lit := [(5,11,false),(5,13,false)]
def c335 : List Lit := [(5,12,false),(5,13,false)]
def c337 : List Lit := [(6,0,false),(6,1,false)]
def c339 : List Lit := [(6,0,false),(6,3,false)]
def c340 : List Lit := [(6,0,false),(6,4,false)]
def c341 : List Lit := [(6,0,false),(6,5,false)]
def c344 : List Lit := [(6,0,false),(6,10,false)]
def c346 : List Lit := [(6,0,false),(6,13,false)]
def c347 : List Lit := [(6,1,false),(6,2,false)]
def c350 : List Lit := [(6,1,false),(6,5,false)]
def c351 : List Lit := [(6,1,false),(6,8,false)]
def c352 : List Lit := [(6,1,false),(6,9,false)]
def c353 : List Lit := [(6,1,false),(6,10,false)]
def c354 : List Lit := [(6,1,false),(6,12,false)]
def c356 : List Lit := [(6,2,false),(6,3,false)]
def c357 : List Lit := [(6,2,false),(6,4,false)]
def c358 : List Lit := [(6,2,false),(6,5,false)]
def c361 : List Lit := [(6,2,false),(6,10,false)]
def c363 : List Lit := [(6,2,false),(6,13,false)]
def c365 : List Lit := [(6,3,false),(6,5,false)]
def c366 : List Lit := [(6,3,false),(6,8,false)]
def c367 : List Lit := [(6,3,false),(6,9,false)]
def c368 : List Lit := [(6,3,false),(6,10,false)]
def c369 : List Lit := [(6,3,false),(6,12,false)]
def c371 : List Lit := [(6,4,false),(6,5,false)]
def c372 : List Lit := [(6,4,false),(6,8,false)]
def c373 : List Lit := [(6,4,false),(6,9,false)]
def c374 : List Lit := [(6,4,false),(6,10,false)]
def c375 : List Lit := [(6,4,false),(6,12,false)]
def c377 : List Lit := [(6,5,false),(6,8,false)]
def c378 : List Lit := [(6,5,false),(6,9,false)]
def c380 : List Lit := [(6,5,false),(6,12,false)]
def c381 : List Lit := [(6,5,false),(6,13,false)]
def c383 : List Lit := [(6,8,false),(6,10,false)]
def c385 : List Lit := [(6,8,false),(6,13,false)]
def c386 : List Lit := [(6,9,false),(6,10,false)]
def c388 : List Lit := [(6,9,false),(6,13,false)]
def c389 : List Lit := [(6,10,false),(6,12,false)]
def c390 : List Lit := [(6,10,false),(6,13,false)]
def c391 : List Lit := [(6,12,false),(6,13,false)]
def c393 : List Lit := [(7,1,false),(7,2,false)]
def c396 : List Lit := [(7,1,false),(7,5,false)]
def c398 : List Lit := [(7,1,false),(7,8,false)]
def c399 : List Lit := [(7,1,false),(7,9,false)]
def c400 : List Lit := [(7,1,false),(7,10,false)]
def c403 : List Lit := [(7,2,false),(7,3,false)]
def c404 : List Lit := [(7,2,false),(7,4,false)]
def c406 : List Lit := [(7,2,false),(7,6,false)]
def c410 : List Lit := [(7,2,false),(7,11,false)]
def c411 : List Lit := [(7,2,false),(7,12,false)]
def c413 : List Lit := [(7,3,false),(7,5,false)]
def c415 : List Lit := [(7,3,false),(7,8,false)]
def c416 : List Lit := [(7,3,false),(7,9,false)]
def c417 : List Lit := [(7,3,false),(7,10,false)]
def c420 : List Lit := [(7,4,false),(7,5,false)]
def c422 : List Lit := [(7,4,false),(7,8,false)]
def c423 : List Lit := [(7,4,false),(7,9,false)]
def c424 : List Lit := [(7,4,false),(7,10,false)]
def c427 : List Lit := [(7,5,false),(7,6,false)]
def c431 : List Lit := [(7,5,false),(7,11,false)]
def c432 : List Lit := [(7,5,false),(7,12,false)]
def c433 : List Lit := [(7,6,false),(7,8,false)]
def c434 : List Lit := [(7,6,false),(7,9,false)]
def c435 : List Lit := [(7,6,false),(7,10,false)]
def c440 : List Lit := [(7,8,false),(7,11,false)]
def c441 : List Lit := [(7,8,false),(7,12,false)]
def c443 : List Lit := [(7,9,false),(7,11,false)]
def c444 : List Lit := [(7,9,false),(7,12,false)]
def c445 : List Lit := [(7,10,false),(7,11,false)]
def c446 : List Lit := [(7,10,false),(7,12,false)]
def c468 : List Lit := [(8,4,false),(8,5,false)]
def c469 : List Lit := [(8,4,false),(8,6,false)]
def c470 : List Lit := [(8,4,false),(8,7,false)]
def c471 : List Lit := [(8,4,false),(8,9,false)]
def c472 : List Lit := [(8,4,false),(8,10,false)]
def c473 : List Lit := [(8,4,false),(8,11,false)]
def c474 : List Lit := [(8,4,false),(8,12,false)]
def c475 : List Lit := [(8,4,false),(8,13,false)]
def c476 : List Lit := [(8,5,false),(8,6,false)]
def c478 : List Lit := [(8,5,false),(8,9,false)]
def c480 : List Lit := [(8,5,false),(8,11,false)]
def c481 : List Lit := [(8,5,false),(8,12,false)]
def c483 : List Lit := [(8,6,false),(8,7,false)]
def c485 : List Lit := [(8,6,false),(8,10,false)]
def c488 : List Lit := [(8,6,false),(8,13,false)]
def c489 : List Lit := [(8,7,false),(8,9,false)]
def c491 : List Lit := [(8,7,false),(8,11,false)]
def c492 : List Lit := [(8,7,false),(8,12,false)]
def c494 : List Lit := [(8,9,false),(8,10,false)]
def c497 : List Lit := [(8,9,false),(8,13,false)]
def c498 : List Lit := [(8,10,false),(8,11,false)]
def c499 : List Lit := [(8,10,false),(8,12,false)]
def c502 : List Lit := [(8,11,false),(8,13,false)]
def c503 : List Lit := [(8,12,false),(8,13,false)]
def c507 : List Lit := [(9,0,false),(9,5,false)]
def c509 : List Lit := [(9,0,false),(9,7,false)]
def c511 : List Lit := [(9,0,false),(9,10,false)]
def c514 : List Lit := [(9,0,false),(9,13,false)]
def c524 : List Lit := [(9,4,false),(9,5,false)]
def c526 : List Lit := [(9,4,false),(9,7,false)]
def c528 : List Lit := [(9,4,false),(9,10,false)]
def c531 : List Lit := [(9,4,false),(9,13,false)]
def c532 : List Lit := [(9,5,false),(9,6,false)]
def c533 : List Lit := [(9,5,false),(9,7,false)]
def c534 : List Lit := [(9,5,false),(9,8,false)]
def c536 : List Lit := [(9,5,false),(9,11,false)]
def c537 : List Lit := [(9,5,false),(9,12,false)]
def c538 : List Lit := [(9,5,false),(9,13,false)]
def c539 : List Lit := [(9,6,false),(9,7,false)]
def c541 : List Lit := [(9,6,false),(9,10,false)]
def c544 : List Lit := [(9,6,false),(9,13,false)]
def c545 : List Lit := [(9,7,false),(9,8,false)]
def c546 : List Lit := [(9,7,false),(9,10,false)]
def c547 : List Lit := [(9,7,false),(9,11,false)]
def c548 : List Lit := [(9,7,false),(9,12,false)]
def c549 : List Lit := [(9,7,false),(9,13,false)]
def c550 : List Lit := [(9,8,false),(9,10,false)]
def c553 : List Lit := [(9,8,false),(9,13,false)]
def c554 : List Lit := [(9,10,false),(9,11,false)]
def c555 : List Lit := [(9,10,false),(9,12,false)]
def c556 : List Lit := [(9,10,false),(9,13,false)]
def c558 : List Lit := [(9,11,false),(9,13,false)]
def c559 : List Lit := [(9,12,false),(9,13,false)]
def c561 : List Lit := [(10,0,false),(10,1,false)]
def c571 : List Lit := [(10,1,false),(10,2,false)]
def c572 : List Lit := [(10,1,false),(10,3,false)]
def c573 : List Lit := [(10,1,false),(10,6,false)]
def c574 : List Lit := [(10,1,false),(10,7,false)]
def c575 : List Lit := [(10,1,false),(10,8,false)]
def c576 : List Lit := [(10,1,false),(10,9,false)]
def c577 : List Lit := [(10,1,false),(10,11,false)]
def c578 : List Lit := [(10,1,false),(10,12,false)]
def c579 : List Lit := [(10,1,false),(10,13,false)]
def c617 : List Lit := [(11,0,false),(11,1,false)]
def c619 : List Lit := [(11,0,false),(11,3,false)]
def c620 : List Lit := [(11,0,false),(11,4,false)]
def c621 : List Lit := [(11,0,false),(11,5,false)]
def c625 : List Lit := [(11,0,false),(11,10,false)]
def c626 : List Lit := [(11,0,false),(11,13,false)]
def c627 : List Lit := [(11,1,false),(11,2,false)]
def c630 : List Lit := [(11,1,false),(11,5,false)]
def c632 : List Lit := [(11,1,false),(11,8,false)]
def c633 : List Lit := [(11,1,false),(11,9,false)]
def c634 : List Lit := [(11,1,false),(11,10,false)]
def c636 : List Lit := [(11,2,false),(11,3,false)]
def c637 : List Lit := [(11,2,false),(11,4,false)]
def c638 : List Lit := [(11,2,false),(11,5,false)]
def c642 : List Lit := [(11,2,false),(11,10,false)]
def c643 : List Lit := [(11,2,false),(11,13,false)]
def c645 : List Lit := [(11,3,false),(11,5,false)]
def c647 : List Lit := [(11,3,false),(11,8,false)]
def c648 : List Lit := [(11,3,false),(11,9,false)]
def c649 : List Lit := [(11,3,false),(11,10,false)]
def c651 : List Lit := [(11,4,false),(11,5,false)]
def c653 : List Lit := [(11,4,false),(11,8,false)]
def c654 : List Lit := [(11,4,false),(11,9,false)]
def c655 : List Lit := [(11,4,false),(11,10,false)]
def c658 : List Lit := [(11,5,false),(11,8,false)]
def c659 : List Lit := [(11,5,false),(11,9,false)]
def c661 : List Lit := [(11,5,false),(11,13,false)]
def c667 : List Lit := [(11,8,false),(11,10,false)]
def c668 : List Lit := [(11,8,false),(11,13,false)]
def c669 : List Lit := [(11,9,false),(11,10,false)]
def c670 : List Lit := [(11,9,false),(11,13,false)]
def c671 : List Lit := [(11,10,false),(11,13,false)]
def c673 : List Lit := [(12,1,false),(12,2,false)]
def c678 : List Lit := [(12,1,false),(12,8,false)]
def c679 : List Lit := [(12,1,false),(12,9,false)]
def c682 : List Lit := [(12,1,false),(12,13,false)]
def c683 : List Lit := [(12,2,false),(12,3,false)]
def c684 : List Lit := [(12,2,false),(12,4,false)]
def c685 : List Lit := [(12,2,false),(12,5,false)]
def c687 : List Lit := [(12,2,false),(12,8,false)]
def c688 : List Lit := [(12,2,false),(12,9,false)]
def c689 : List Lit := [(12,2,false),(12,10,false)]
def c691 : List Lit := [(12,2,false),(12,13,false)]
def c693 : List Lit := [(12,3,false),(12,5,false)]
def c695 : List Lit := [(12,3,false),(12,8,false)]
def c696 : List Lit := [(12,3,false),(12,9,false)]
def c697 : List Lit := [(12,3,false),(12,10,false)]
def c699 : List Lit := [(12,3,false),(12,13,false)]
def c700 : List Lit := [(12,4,false),(12,5,false)]
def c702 : List Lit := [(12,4,false),(12,8,false)]
def c703 : List Lit := [(12,4,false),(12,9,false)]
def c704 : List Lit := [(12,4,false),(12,10,false)]
def c708 : List Lit := [(12,5,false),(12,8,false)]
def c709 : List Lit := [(12,5,false),(12,9,false)]
def c712 : List Lit := [(12,5,false),(12,13,false)]
def c718 : List Lit := [(12,8,false),(12,9,false)]
def c719 : List Lit := [(12,8,false),(12,10,false)]
def c721 : List Lit := [(12,8,false),(12,13,false)]
def c722 : List Lit := [(12,9,false),(12,10,false)]
def c724 : List Lit := [(12,9,false),(12,13,false)]
def c726 : List Lit := [(12,10,false),(12,13,false)]
def c729 : List Lit := [(13,1,false),(13,2,false)]
def c730 : List Lit := [(13,1,false),(13,4,false)]
def c732 : List Lit := [(13,1,false),(13,6,false)]
def c734 : List Lit := [(13,1,false),(13,8,false)]
def c735 : List Lit := [(13,1,false),(13,9,false)]
def c737 : List Lit := [(13,1,false),(13,11,false)]
def c738 : List Lit := [(13,1,false),(13,12,false)]
def c739 : List Lit := [(13,2,false),(13,4,false)]
def c740 : List Lit := [(13,2,false),(13,5,false)]
def c741 : List Lit := [(13,2,false),(13,6,false)]
def c742 : List Lit := [(13,2,false),(13,7,false)]
def c745 : List Lit := [(13,2,false),(13,10,false)]
def c746 : List Lit := [(13,2,false),(13,11,false)]
def c747 : List Lit := [(13,2,false),(13,12,false)]
def c748 : List Lit := [(13,4,false),(13,5,false)]
def c749 : List Lit := [(13,4,false),(13,6,false)]
def c750 : List Lit := [(13,4,false),(13,7,false)]
def c751 : List Lit := [(13,4,false),(13,8,false)]
def c752 : List Lit := [(13,4,false),(13,9,false)]
def c753 : List Lit := [(13,4,false),(13,10,false)]
def c754 : List Lit := [(13,4,false),(13,11,false)]
def c755 : List Lit := [(13,4,false),(13,12,false)]
def c756 : List Lit := [(13,5,false),(13,6,false)]
def c758 : List Lit := [(13,5,false),(13,8,false)]
def c759 : List Lit := [(13,5,false),(13,9,false)]
def c761 : List Lit := [(13,5,false),(13,11,false)]
def c762 : List Lit := [(13,5,false),(13,12,false)]
def c763 : List Lit := [(13,6,false),(13,7,false)]
def c764 : List Lit := [(13,6,false),(13,8,false)]
def c765 : List Lit := [(13,6,false),(13,9,false)]
def c766 : List Lit := [(13,6,false),(13,10,false)]
def c767 : List Lit := [(13,6,false),(13,11,false)]
def c768 : List Lit := [(13,6,false),(13,12,false)]
def c769 : List Lit := [(13,7,false),(13,8,false)]
def c770 : List Lit := [(13,7,false),(13,9,false)]
def c772 : List Lit := [(13,7,false),(13,11,false)]
def c773 : List Lit := [(13,7,false),(13,12,false)]
def c775 : List Lit := [(13,8,false),(13,10,false)]
def c776 : List Lit := [(13,8,false),(13,11,false)]
def c777 : List Lit := [(13,8,false),(13,12,false)]
def c778 : List Lit := [(13,9,false),(13,10,false)]
def c779 : List Lit := [(13,9,false),(13,11,false)]
def c780 : List Lit := [(13,9,false),(13,12,false)]
def c781 : List Lit := [(13,10,false),(13,11,false)]
def c782 : List Lit := [(13,10,false),(13,12,false)]
def c783 : List Lit := [(13,11,false),(13,12,false)]
def c784 : List Lit := [(3,5,true),(5,0,true),(5,2,true),(5,3,true),(5,8,true),(5,9,true),(5,10,true),(5,11,true),(5,12,true),(5,13,true),(10,1,true)]
def c785 : List Lit := [(3,0,true),(3,7,true),(3,8,true),(4,2,true),(4,3,true),(4,9,true),(4,10,true),(4,11,true),(4,12,true),(4,13,true),(8,5,true),(8,6,true),(8,9,true),(8,10,true),(8,11,true),(8,12,true),(8,13,true),(12,1,true),(12,4,true),(12,8,true)]
def c786 : List Lit := [(10,0,true),(10,2,true),(10,3,true),(10,6,true),(10,7,true),(10,8,true),(10,9,true),(10,11,true),(10,12,true),(10,13,true)]
def c787 : List Lit := [(3,10,true),(4,0,true),(4,2,true),(4,3,true),(4,7,true),(4,8,true),(4,9,true),(4,11,true),(4,12,true),(4,13,true)]
def c788 : List Lit := [(4,1,true),(4,10,true),(6,0,true),(6,2,true),(6,3,true),(6,4,true),(6,8,true),(6,9,true),(6,12,true),(6,13,true)]
def c789 : List Lit := [(9,0,true),(9,5,true),(9,7,true),(9,10,true),(12,1,true),(12,3,true),(12,5,true),(12,10,true),(13,1,true),(13,5,true),(13,7,true),(13,10,true)]
def c790 : List Lit := [(9,4,true),(9,5,true),(9,6,true),(9,10,true),(9,11,true),(11,0,true),(11,2,true),(11,8,true),(11,9,true),(11,13,true)]
def c791 : List Lit := [(0,2,true),(0,5,true),(0,7,true),(0,9,true),(0,10,true),(0,13,true),(3,0,true),(3,6,true),(3,11,true),(3,12,true)]
def c792 : List Lit := [(9,0,true),(9,4,true),(9,6,true),(9,11,true),(9,12,true),(13,1,true),(13,4,true),(13,6,true),(13,11,true),(13,12,true)]
def c793 : List Lit := [(5,1,true),(5,3,true),(5,4,true),(5,11,true),(5,12,true),(7,2,true),(7,5,true),(7,8,true),(7,9,true),(7,10,true),(9,4,true),(9,6,true),(9,7,true),(9,11,true),(9,12,true)]
def c794 : List Lit := [(2,3,true),(2,4,true),(2,6,true),(2,11,true),(2,12,true),(12,2,true),(12,5,true),(12,8,true),(12,10,true),(12,13,true)]
def c795 : List Lit := [(2,0,true),(2,4,true),(2,6,true),(2,8,true),(2,11,true),(2,12,true),(3,0,true),(3,6,true),(3,8,true),(3,9,true),(3,11,true),(3,12,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true)]
def c796 : List Lit := [(4,1,true),(4,10,true),(4,11,true),(4,12,true),(12,2,true),(12,3,true),(12,4,true),(12,8,true),(12,9,true),(12,13,true)]
def c797 : List Lit := [(0,2,true),(0,4,true),(0,7,true),(0,9,true),(0,13,true),(4,0,true),(4,1,true),(4,10,true),(4,11,true),(4,12,true)]
def c798 : List Lit := [(9,4,true),(9,5,true),(9,6,true),(9,10,true),(9,11,true),(9,12,true),(12,2,true),(12,8,true),(12,9,true),(12,13,true)]
def c799 : List Lit := [(0,1,true),(0,5,true),(0,6,true),(0,10,true),(0,11,true),(0,12,true),(4,1,true),(4,3,true),(4,8,true),(4,10,true),(4,11,true),(4,12,true),(9,5,true),(9,6,true),(9,8,true),(9,10,true),(9,11,true),(9,12,true),(12,2,true),(12,4,true),(12,9,true),(12,13,true)]
def c800 : List Lit := [(2,0,true),(2,5,true),(2,6,true),(2,8,true),(2,10,true),(2,11,true),(2,12,true),(4,0,true),(4,1,true),(4,8,true),(4,9,true),(4,10,true),(4,11,true),(4,12,true),(8,4,true),(8,7,true),(8,13,true)]
def c801 : List Lit := [(6,0,true),(6,2,true),(6,5,true),(6,8,true),(6,9,true),(6,10,true),(6,12,true),(9,4,true),(9,6,true),(9,13,true)]
def c802 : List Lit := [(5,1,true),(5,3,true),(5,4,true),(5,13,true),(9,4,true),(9,6,true),(9,7,true),(9,13,true)]
def c803 : List Lit := [(2,0,true),(2,3,true),(2,4,true),(2,7,true),(2,8,true),(2,13,true),(4,2,true),(4,10,true),(4,11,true),(4,12,true),(12,1,true),(12,3,true),(12,4,true),(12,8,true),(12,9,true),(12,13,true)]
def c804 : List Lit := [(4,0,true),(4,2,true),(4,7,true),(4,8,true),(4,9,true),(4,11,true),(4,12,true),(9,4,true),(9,10,true),(9,13,true)]
def c805 : List Lit := [(13,2,true),(13,4,true),(13,6,true),(13,8,true),(13,9,true),(13,11,true),(13,12,true)]
def c806 : List Lit := [(0,2,true),(0,4,true),(0,6,true),(0,9,true),(0,11,true),(0,12,true),(12,1,true),(12,5,true),(12,10,true),(12,13,true)]
def c807 : List Lit := [(9,5,true),(9,7,true),(9,10,true),(9,13,true)]
def c808 : List Lit := [(3,5,true),(3,7,true),(3,10,true),(3,13,true),(13,2,true),(13,6,true),(13,8,true),(13,9,true),(13,11,true),(13,12,true)]
def c809 : List Lit := [(4,1,true),(4,7,true),(4,10,true),(4,13,true),(13,2,true),(13,4,true),(13,8,true),(13,9,true),(13,11,true),(13,12,true)]
def c810 : List Lit := [(8,4,true),(8,6,true),(8,9,true),(8,11,true),(8,12,true),(12,1,true),(12,5,true),(12,8,true),(12,10,true),(12,13,true)]
def c811 : List Lit := [(2,3,true),(2,5,true),(2,7,true),(2,10,true),(2,13,true)]
def c812 : List Lit := [(9,4,true),(9,6,true),(9,11,true),(9,13,true),(11,0,true),(11,2,true),(11,5,true),(11,8,true),(11,9,true),(11,10,true)]
def c813 : List Lit := [(4,0,true),(4,2,true),(4,8,true),(4,9,true),(4,10,true),(4,12,true),(6,1,true),(6,3,true),(6,4,true),(6,13,true),(9,4,true),(9,7,true),(9,11,true),(9,13,true)]
def c814 : List Lit := [(6,1,true),(6,5,true),(6,10,true),(6,13,true),(13,2,true),(13,4,true),(13,6,true),(13,8,true),(13,9,true),(13,12,true)]
def c815 : List Lit := [(4,0,true),(4,2,true),(4,8,true),(4,9,true),(4,10,true),(4,11,true),(9,4,true),(9,7,true),(9,12,true),(9,13,true),(11,1,true),(11,3,true),(11,4,true),(11,13,true)]
def c816 : List Lit := [(11,1,true),(11,5,true),(11,10,true),(11,13,true),(13,2,true),(13,4,true),(13,6,true),(13,8,true),(13,9,true),(13,11,true)]
def c817 : List Lit := [(9,4,true),(9,6,true),(9,11,true),(9,12,true),(9,13,true),(12,2,true),(12,5,true),(12,8,true),(12,9,true),(12,10,true)]
def c818 : List Lit := [(7,1,true),(7,3,true),(7,4,true),(7,6,true),(7,11,true),(7,12,true),(9,0,true),(9,4,true),(9,6,true),(9,11,true),(9,12,true),(9,13,true)]
def c819 : List Lit := [(3,6,true),(3,7,true),(3,11,true),(3,12,true),(3,13,true),(5,1,true),(5,4,true),(5,11,true),(5,12,true),(5,13,true),(13,2,true),(13,5,true),(13,8,true),(13,9,true),(13,10,true)]
def c820 : List Lit := [(0,1,true),(0,4,true),(0,6,true),(0,11,true),(0,12,true),(0,13,true),(9,4,true),(9,6,true),(9,8,true),(9,11,true),(9,12,true),(9,13,true),(12,2,true),(12,5,true),(12,9,true),(12,10,true)]
def c821 : List Lit := [(4,1,true),(4,7,true),(4,10,true),(4,11,true),(4,12,true),(4,13,true),(13,2,true),(13,4,true),(13,8,true),(13,9,true)]
def c822 : List Lit := [(3,5,true),(3,6,true),(3,7,true),(3,10,true),(3,11,true),(3,12,true),(3,13,true),(13,2,true),(13,8,true),(13,9,true)]
def c824 : List Lit := [(9,6,false)]
def c825 : List Lit := [(9,5,true),(9,7,true),(9,10,true),(12,2,false),(12,10,true),(13,1,true),(13,5,true),(13,7,true),(13,10,true)]
def c826 : List Lit := [(9,4,true),(9,5,true),(9,10,true),(9,11,true),(9,12,true),(12,5,false)]
def c827 : List Lit := [(13,5,false)]
def c828 : List Lit := [(13,1,false)]
def c829 : List Lit := [(9,0,false)]
def c830 : List Lit := [(9,5,true),(9,7,true),(9,10,true),(12,13,false),(13,7,true),(13,10,true)]
def c831 : List Lit := [(9,4,true),(9,5,true),(9,10,true),(9,11,true),(9,12,true),(12,3,false)]
def c833 : List Lit := [(9,4,true),(9,11,true),(9,12,true),(13,7,false)]
def c834 : List Lit := [(9,4,true),(9,5,true),(9,10,true),(9,11,true),(9,12,true),(12,10,false)]
def c835 : List Lit := [(9,4,true),(9,11,true),(9,12,true),(13,10,false)]
def c836 : List Lit := [(9,5,true),(9,7,true),(9,10,true)]
def c837 : List Lit := [(9,4,true),(9,11,true),(9,13,true),(11,5,true),(11,8,true),(11,9,true),(11,10,true),(11,13,true),(13,2,true),(13,4,true),(13,6,true),(13,8,true),(13,9,true),(13,11,true)]
def c838 : List Lit := [(9,5,true),(9,10,true),(11,8,true),(11,9,true),(11,10,true),(11,13,true),(13,4,true),(13,6,true),(13,11,true)]
def c839 : List Lit := [(11,8,false),(13,2,true),(13,4,true),(13,6,true),(13,8,true),(13,9,true),(13,11,true)]
def c840 : List Lit := [(9,5,true),(9,10,true),(11,5,true),(11,10,true),(11,13,true),(13,4,true),(13,6,true),(13,11,true)]
def c841 : List Lit := [(9,5,true),(9,10,true),(11,5,true),(11,10,true),(13,4,true),(13,6,true),(13,11,true)]
def c842 : List Lit := [(9,5,true),(9,10,true),(11,10,false)]
def c844 : List Lit := [(0,2,true),(0,4,true),(0,9,true),(0,11,false),(4,0,true),(4,1,true),(4,10,true),(4,11,true),(4,12,true)]
def c845 : List Lit := [(0,2,true),(0,4,true),(0,7,false),(0,9,true),(0,11,true),(12,1,true),(12,5,true),(12,10,true),(12,13,true)]
def c846 : List Lit := [(0,2,true),(0,4,true),(0,9,true),(4,0,true),(4,1,true),(4,10,true),(4,11,true),(4,12,true),(12,1,true),(12,5,true),(12,10,true),(12,13,true)]
def c848 : List Lit := [(3,8,false),(13,2,true),(13,8,true),(13,9,true)]
def c851 : List Lit := [(2,6,false)]
def c852 : List Lit := [(2,0,true),(2,4,true),(2,8,true),(2,11,true),(2,12,true),(3,0,true),(3,8,true),(3,11,true),(3,13,false),(8,5,true),(8,7,true),(8,10,true),(8,13,true)]
def c853 : List Lit := [(2,0,true),(2,4,true),(2,8,true),(2,11,true),(2,12,true),(3,0,true),(3,7,true),(3,8,true),(3,10,true),(3,11,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true),(13,2,true),(13,6,true),(13,8,true),(13,9,true),(13,11,true),(13,12,true)]
def c854 : List Lit := [(2,0,true),(2,4,true),(2,8,true),(2,11,true),(2,12,true),(3,0,true),(3,7,true),(3,8,true),(3,10,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true),(13,2,true),(13,6,true),(13,8,true),(13,9,true),(13,11,true),(13,12,true)]
def c855 : List Lit := [(2,0,true),(2,4,true),(2,8,true),(2,11,true),(2,12,true),(3,0,true),(3,8,true),(3,10,false),(8,5,true),(8,7,true),(8,10,true),(8,13,true)]
def c856 : List Lit := [(9,5,false),(13,4,true),(13,6,true),(13,11,true),(13,12,true)]
def c857 : List Lit := [(9,4,false)]
def c858 : List Lit := [(2,0,true),(2,4,true),(2,8,true),(2,11,true),(2,12,true),(3,0,true),(3,7,true),(3,8,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true),(13,4,false),(13,6,true),(13,11,true),(13,12,true)]
def c859 : List Lit := [(9,7,false),(13,4,true),(13,6,true),(13,11,true),(13,12,true)]
def c860 : List Lit := [(9,5,true),(13,4,true),(13,6,true),(13,11,true),(13,12,true)]
def c861 : List Lit := [(2,0,true),(2,4,true),(2,8,true),(2,11,true),(2,12,true),(3,0,true),(3,7,false),(3,8,true),(3,11,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true)]
def c863 : List Lit := [(2,0,true),(2,4,true),(2,8,true),(2,11,true),(2,12,true),(3,0,true),(3,6,true),(3,8,true),(3,11,true),(3,12,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true),(13,2,true),(13,8,true),(13,9,true)]
def c864 : List Lit := [(4,8,false),(13,2,true),(13,4,true),(13,8,true),(13,9,true)]
def c865 : List Lit := [(3,0,true),(3,7,true),(3,8,true),(4,2,true),(4,3,true),(4,9,true),(4,10,true),(4,11,true),(4,12,true),(4,13,true),(8,4,false),(8,5,true),(8,10,true),(8,13,true),(12,1,true),(12,4,true),(12,8,true)]
def c866 : List Lit := [(2,0,true),(2,3,true),(2,4,true),(2,8,true),(2,10,false),(4,2,true),(4,10,true),(4,11,true),(4,12,true),(12,1,true),(12,3,true),(12,4,true),(12,8,true),(12,9,true),(12,13,true)]
def c867 : List Lit := [(2,0,true),(2,3,true),(2,4,true),(2,8,true),(2,11,true),(2,12,true),(3,0,true),(3,7,true),(3,8,true),(4,0,true),(4,1,true),(4,2,true),(4,3,true),(4,8,true),(4,9,true),(4,10,true),(4,11,true),(4,12,true),(4,13,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true),(12,5,true),(12,8,true),(12,10,true),(12,13,true)]
def c868 : List Lit := [(9,11,true),(9,12,true),(9,13,true),(12,4,false)]
def c869 : List Lit := [(4,3,false),(13,2,true),(13,4,true),(13,8,true),(13,9,true)]
def c872 : List Lit := [(2,0,true),(2,3,false),(2,8,true),(2,11,true),(2,12,true),(4,0,true),(4,1,true),(4,8,true),(4,9,true),(4,10,true),(4,11,true),(4,12,true),(8,4,true),(8,7,true),(8,13,true)]
def c873 : List Lit := [(9,13,false)]
def c875 : List Lit := [(9,12,false)]
def c876 : List Lit := [(9,5,true),(9,10,true),(12,2,true),(12,8,true),(12,9,true)]
def c877 : List Lit := [(4,1,false),(9,10,true)]
def c878 : List Lit := [(4,11,true),(4,12,true),(9,10,true),(12,2,true),(12,3,true),(12,4,true),(12,8,true),(12,9,true),(12,13,true)]
def c879 : List Lit := [(5,11,false),(9,7,true)]
def c880 : List Lit := [(10,1,false)]
def c882 : List Lit := [(6,3,false)]
def c884 : List Lit := [(6,4,false)]
def c885 : List Lit := [(9,11,false)]
def c889 : List Lit := [(6,13,false)]
def c890 : List Lit := [(6,1,false)]
def c892 : List Lit := [(3,5,true),(5,4,false)]
def c893 : List Lit := [(3,5,true),(5,3,true),(5,13,true),(9,7,true)]
def c895 : List Lit := [(7,2,false)]
def c897 : List Lit := [(7,10,false)]
def c899 : List Lit := [(7,8,false)]
def c902 : List Lit := [(3,10,true),(4,1,false)]
def c903 : List Lit := [(3,10,true),(4,0,true),(4,2,true),(4,8,true),(4,9,true),(4,12,true),(9,7,true)]
def c904 : List Lit := [(4,1,true),(4,10,true),(4,11,true),(4,12,true),(12,2,true),(12,5,false),(12,8,true),(12,9,true)]
def c905 : List Lit := [(4,1,true),(4,10,true),(4,11,true),(4,12,true),(9,10,false),(12,2,true),(12,8,true),(12,9,true)]
def c906 : List Lit := [(8,5,false),(12,1,true),(12,5,true),(12,8,true),(12,10,true),(12,13,true)]
def c909 : List Lit := [(2,5,false),(2,8,true),(2,11,true),(2,12,true),(3,0,true),(3,6,true),(3,8,true),(3,9,true),(3,11,true),(3,12,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true)]
def c911 : List Lit := [(2,11,false)]
def c912 : List Lit := [(2,4,false)]
def c914 : List Lit := [(7,5,false)]
def c915 : List Lit := [(3,5,true),(5,3,true),(7,9,true),(9,7,true)]
def c916 : List Lit := [(9,5,true),(13,9,false)]
def c918 : List Lit := [(9,5,true),(13,2,false)]
def c919 : List Lit := [(2,0,true),(2,8,true),(2,12,true),(3,0,true),(3,6,true),(3,8,true),(3,11,true),(3,12,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true),(9,5,true)]
def c920 : List Lit := [(9,5,false),(13,8,false)]
def c921 : List Lit := [(2,0,true),(2,8,true),(2,12,true),(3,0,true),(3,6,true),(3,8,true),(3,11,true),(3,12,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true),(13,6,false)]
def c922 : List Lit := [(2,0,true),(2,8,true),(2,12,true),(3,0,true),(3,7,true),(3,8,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true),(13,6,true),(13,9,false)]
def c923 : List Lit := [(2,0,true),(2,8,true),(2,12,true),(3,0,true),(3,6,true),(3,8,true),(3,11,true),(3,12,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true)]
def c924 : List Lit := [(3,10,true),(4,13,false),(9,7,true)]
def c925 : List Lit := [(3,10,true),(4,1,true),(4,10,true),(4,11,true),(4,12,true),(9,7,true),(13,2,true),(13,4,true),(13,8,true),(13,9,true)]
def c927 : List Lit := [(6,8,false),(13,2,true),(13,4,true),(13,6,true),(13,8,true),(13,9,true),(13,12,true)]
def c928 : List Lit := [(4,1,true),(4,10,true),(6,10,false)]
def c929 : List Lit := [(4,1,true),(4,10,true),(13,2,true),(13,4,true),(13,6,true),(13,8,true),(13,9,true),(13,12,true)]
def c930 : List Lit := [(2,0,true),(2,8,true),(2,12,true),(3,0,true),(3,8,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true),(13,6,true),(13,11,true),(13,12,true)]
def c931 : List Lit := [(3,0,false),(13,2,true),(13,8,true),(13,9,true)]
def c932 : List Lit := [(0,2,false),(9,8,true),(12,2,true),(12,5,true),(12,9,true),(12,10,true)]
def c933 : List Lit := [(0,4,true),(0,11,true),(4,0,true),(4,1,true),(4,10,true),(4,11,true),(4,12,true),(9,8,true),(12,1,true),(12,2,true),(12,5,true),(12,9,true),(12,10,true),(12,13,true)]
def c934 : List Lit := [(0,4,false),(3,0,true),(3,6,true),(3,11,true),(3,12,true)]
def c935 : List Lit := [(0,2,true),(0,7,true),(0,9,true),(0,12,false),(0,13,true),(3,0,true),(3,6,true),(3,11,true),(3,12,true)]
def c936 : List Lit := [(0,2,true),(0,9,true),(0,11,true),(0,13,true),(3,0,true),(3,6,true),(3,11,true),(3,12,true),(12,1,true),(12,5,true),(12,10,true),(12,13,true)]
def c937 : List Lit := [(0,2,true),(0,9,true),(0,11,false),(0,13,true),(3,0,true),(3,6,true),(3,11,true),(3,12,true)]
def c938 : List Lit := [(12,13,false)]
def c939 : List Lit := [(0,2,true),(0,9,true),(0,13,true),(3,0,true),(3,6,true),(3,11,true),(3,12,true),(12,5,true),(12,10,true)]
def c940 : List Lit := [(9,7,false),(12,5,false)]
def c941 : List Lit := [(4,1,true),(4,10,true),(4,12,true),(12,5,false)]
def c942 : List Lit := [(4,0,true),(4,2,true),(4,8,true),(4,9,true),(4,10,true),(4,11,true),(9,7,true),(11,5,false)]
def c943 : List Lit := [(11,4,false)]
def c944 : List Lit := [(4,0,true),(4,2,true),(4,8,true),(4,9,true),(4,10,true),(4,11,true),(9,7,true),(11,0,false)]
def c945 : List Lit := [(11,3,false)]
def c946 : List Lit := [(4,0,true),(4,2,true),(4,8,true),(4,9,true),(4,10,true),(4,11,true),(9,7,true),(11,2,false)]
def c947 : List Lit := [(11,1,false)]
def c948 : List Lit := [(4,1,true),(4,10,true),(4,11,true),(4,12,true),(12,2,true),(12,8,true),(12,9,true)]
def c949 : List Lit := [(3,5,true),(3,7,true),(3,10,true),(3,13,true),(4,1,true),(4,10,true),(4,11,true),(4,12,true),(9,7,true),(13,2,true),(13,8,true),(13,9,true)]
def c950 : List Lit := [(13,8,false)]
def c951 : List Lit := [(4,10,true),(9,7,true),(13,4,true),(13,6,true),(13,12,true)]
def c952 : List Lit := [(4,1,false),(9,7,true)]
def c953 : List Lit := [(9,8,false),(12,1,true),(12,3,true),(12,5,true),(12,10,true)]
def c954 : List Lit := [(0,4,true),(4,0,true),(4,1,true),(4,10,true),(4,11,true),(4,12,true),(12,2,true),(12,9,true)]
def c955 : List Lit := [(0,4,false),(3,10,false)]
def c956 : List Lit := [(3,6,false),(3,10,true),(4,10,true),(4,11,true),(4,12,true),(9,7,true),(13,2,true),(13,9,true)]
def c957 : List Lit := [(0,4,false),(3,13,false)]
def c958 : List Lit := [(3,10,true),(3,12,false),(3,13,true),(4,10,true),(4,11,true),(4,12,true),(9,7,true),(13,2,true),(13,9,true)]
def c959 : List Lit := [(0,4,false),(4,10,true),(4,11,true),(4,12,true),(9,7,true),(13,2,true),(13,9,true)]
def c961 : List Lit := [(8,10,false),(12,1,true),(12,5,true),(12,8,true),(12,10,true)]
def c962 : List Lit := [(2,12,false)]
def c963 : List Lit := [(2,0,true),(2,8,true),(3,0,true),(3,6,true),(3,8,true),(3,11,true),(3,12,true),(8,12,false)]
def c964 : List Lit := [(0,9,false),(9,8,true),(12,2,true),(12,5,true),(12,9,true),(12,10,true)]
def c965 : List Lit := [(0,4,true),(3,0,true),(3,6,true),(3,11,true),(3,12,true),(12,8,false)]
def c967 : List Lit := [(8,7,false),(12,1,true),(12,5,true),(12,8,true),(12,10,true)]
def c968 : List Lit := [(2,8,true),(3,0,true),(3,6,true),(3,8,true),(3,9,true),(3,11,true),(3,12,true),(8,5,true),(8,7,true),(8,10,true),(8,13,true)]
def c969 : List Lit := [(2,8,false)]
def c970 : List Lit := [(13,2,false)]
def c971 : List Lit := [(2,0,true),(3,0,true),(3,6,true),(3,8,true),(3,11,true),(3,12,true),(8,7,true),(12,1,true),(12,5,true),(12,10,true)]
def c972 : List Lit := [(13,9,false)]
def c974 : List Lit := [(3,6,true),(3,11,true),(3,12,true),(12,8,false)]
def c975 : List Lit := [(3,5,true),(3,7,true),(3,10,true),(3,13,true),(13,6,true),(13,12,true)]
def c976 : List Lit := [(3,10,true),(4,10,false)]
def c977 : List Lit := [(0,4,false),(4,1,true),(4,3,true),(4,8,true),(4,10,true),(4,11,true),(4,12,true),(9,5,true),(9,8,true),(9,10,true),(12,2,true),(12,9,true)]
def c978 : List Lit := [(3,5,true),(3,7,true),(3,10,true),(3,13,true),(13,4,false)]
def c979 : List Lit := [(3,6,false),(4,11,true),(4,12,true),(9,8,true),(12,1,true),(12,2,true),(12,5,true),(12,9,true),(12,10,true)]
def c980 : List Lit := [(3,5,true),(3,7,true),(3,10,true),(3,13,true),(9,5,true),(9,10,true),(13,6,true)]
def c981 : List Lit := [(3,6,false),(4,12,true),(9,8,true),(12,1,true),(12,2,true),(12,5,true),(12,9,true),(12,10,true)]
def c982 : List Lit := [(4,1,true),(4,7,true),(4,10,true),(4,13,true),(13,6,false)]
def c983 : List Lit := [(3,5,true),(3,7,true),(3,10,true),(3,13,true),(9,7,false),(13,6,true)]
def c984 : List Lit := [(3,6,false),(9,8,true),(12,1,true),(12,2,true),(12,5,true),(12,9,true),(12,10,true)]
def c985 : List Lit := [(11,13,false)]
def c986 : List Lit := [(4,12,false),(9,7,true)]
def c987 : List Lit := [(4,2,false),(13,4,true),(13,12,false)]
def c988 : List Lit := [(4,7,false),(9,7,true)]
def c989 : List Lit := [(4,9,false),(13,4,true),(13,12,false)]
def c990 : List Lit := [(4,2,true),(4,8,true),(4,10,true),(9,7,true),(13,4,true),(13,6,true)]
def c991 : List Lit := [(3,6,true),(3,9,true),(3,11,true),(3,12,true),(4,1,true),(4,10,true),(4,11,true),(4,12,true),(12,8,true),(12,9,true)]
def c992 : List Lit := [(3,10,false),(4,1,true),(4,10,true),(4,11,true),(4,12,true)]
def c994 : List Lit := [(8,13,false),(12,1,true),(12,5,true),(12,8,true),(12,10,true)]
def c995 : List Lit := [(2,0,false)]
def c996 : List Lit := [(8,5,true),(8,7,true),(8,10,true),(8,13,true),(13,6,true),(13,12,true)]
def c998 : List Lit := [(3,7,false),(8,5,true),(8,7,true),(8,10,true),(8,13,true)]
def c999 : List Lit := [(4,13,true),(12,1,true),(12,5,true),(12,8,true),(12,10,true),(13,6,false)]
def c1000 : List Lit := [(12,1,true),(12,5,true),(12,8,true),(12,10,true),(13,6,false)]
def c1001 : List Lit := [(12,1,true),(12,5,true),(12,8,true),(12,10,true)]
def c1002 : List Lit := [(12,5,true),(12,8,true),(12,10,true)]
def c1005 : List Lit := [(3,6,true),(3,7,true),(3,11,true),(3,12,true),(3,13,true),(5,3,false)]
def c1006 : List Lit := [(7,9,false)]
def c1007 : List Lit := [(4,10,false)]
def c1008 : List Lit := [(4,1,true),(4,11,true),(4,12,true),(12,8,true)]
def c1009 : List Lit := [(3,12,false),(4,11,true),(9,7,true)]
def c1010 : List Lit := [(4,11,true),(9,7,true)]
def c1011 : List Lit := [(9,7,true)]
def c1012 : List Lit := [(3,11,false),(13,6,true)]
def c1013 : List Lit := [(13,6,true)]
def c1014 : List Lit := [(4,11,false)]
def c1015 : List Lit := [(4,0,false)]
def c1016 : List Lit := [(4,7,true)]
def c1017 : List Lit := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d824 (e : ℕ → ℕ)
    (h532 : Sat e c532)
    (h539 : Sat e c539)
    (h541 : Sat e c541)
    (h544 : Sat e c544)
    (h807 : Sat e c807)
    : Sat e c824 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,5,false) h532 u0 (by decide)
  have u2 := propagate (9,7,false) h539 u1 (by decide)
  have u3 := propagate (9,10,false) h541 u2 (by decide)
  have u4 := propagate (9,13,false) h544 u3 (by decide)
  exact conflict h807 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d825 (e : ℕ → ℕ)
    (h514 : Sat e c514)
    (h673 : Sat e c673)
    (h683 : Sat e c683)
    (h685 : Sat e c685)
    (h789 : Sat e c789)
    (h807 : Sat e c807)
    : Sat e c825 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (12,1,false) h673 u0 (by decide)
  have u2 := propagate (12,3,false) h683 u1 (by decide)
  have u3 := propagate (12,5,false) h685 u2 (by decide)
  have u4 := propagate (9,0,true) h789 u3 (by decide)
  have u5 := propagate (9,13,true) h807 u4 (by decide)
  exact conflict h514 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d826 (e : ℕ → ℕ)
    (h685 : Sat e c685)
    (h708 : Sat e c708)
    (h709 : Sat e c709)
    (h712 : Sat e c712)
    (h798 : Sat e c798)
    (h824 : Sat e c824)
    : Sat e c826 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (12,2,false) h685 u0 (by decide)
  have u2 := propagate (12,8,false) h708 u1 (by decide)
  have u3 := propagate (12,9,false) h709 u2 (by decide)
  have u4 := propagate (12,13,false) h712 u3 (by decide)
  have u5 := propagate (9,6,true) h798 u4 (by decide)
  exact conflict h824 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d827 (e : ℕ → ℕ)
    (h740 : Sat e c740)
    (h748 : Sat e c748)
    (h756 : Sat e c756)
    (h758 : Sat e c758)
    (h759 : Sat e c759)
    (h761 : Sat e c761)
    (h762 : Sat e c762)
    (h805 : Sat e c805)
    : Sat e c827 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,2,false) h740 u0 (by decide)
  have u2 := propagate (13,4,false) h748 u1 (by decide)
  have u3 := propagate (13,6,false) h756 u2 (by decide)
  have u4 := propagate (13,8,false) h758 u3 (by decide)
  have u5 := propagate (13,9,false) h759 u4 (by decide)
  have u6 := propagate (13,11,false) h761 u5 (by decide)
  have u7 := propagate (13,12,false) h762 u6 (by decide)
  exact conflict h805 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d828 (e : ℕ → ℕ)
    (h729 : Sat e c729)
    (h730 : Sat e c730)
    (h732 : Sat e c732)
    (h734 : Sat e c734)
    (h735 : Sat e c735)
    (h737 : Sat e c737)
    (h738 : Sat e c738)
    (h805 : Sat e c805)
    : Sat e c828 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,2,false) h729 u0 (by decide)
  have u2 := propagate (13,4,false) h730 u1 (by decide)
  have u3 := propagate (13,6,false) h732 u2 (by decide)
  have u4 := propagate (13,8,false) h734 u3 (by decide)
  have u5 := propagate (13,9,false) h735 u4 (by decide)
  have u6 := propagate (13,11,false) h737 u5 (by decide)
  have u7 := propagate (13,12,false) h738 u6 (by decide)
  exact conflict h805 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d829 (e : ℕ → ℕ)
    (h507 : Sat e c507)
    (h509 : Sat e c509)
    (h511 : Sat e c511)
    (h514 : Sat e c514)
    (h807 : Sat e c807)
    : Sat e c829 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,5,false) h507 u0 (by decide)
  have u2 := propagate (9,7,false) h509 u1 (by decide)
  have u3 := propagate (9,10,false) h511 u2 (by decide)
  have u4 := propagate (9,13,false) h514 u3 (by decide)
  exact conflict h807 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d830 (e : ℕ → ℕ)
    (h682 : Sat e c682)
    (h699 : Sat e c699)
    (h712 : Sat e c712)
    (h726 : Sat e c726)
    (h789 : Sat e c789)
    (h827 : Sat e c827)
    (h828 : Sat e c828)
    (h829 : Sat e c829)
    : Sat e c830 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,0,false) h829 u0 (by decide)
  have u2 := propagate (12,1,false) h682 u1 (by decide)
  have u3 := propagate (12,3,false) h699 u2 (by decide)
  have u4 := propagate (12,5,false) h712 u3 (by decide)
  have u5 := propagate (12,10,false) h726 u4 (by decide)
  have u6 := propagate (13,1,false) h828 u5 (by decide)
  have u7 := propagate (13,5,false) h827 u6 (by decide)
  exact conflict h789 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d831 (e : ℕ → ℕ)
    (h683 : Sat e c683)
    (h695 : Sat e c695)
    (h696 : Sat e c696)
    (h699 : Sat e c699)
    (h798 : Sat e c798)
    (h824 : Sat e c824)
    : Sat e c831 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (12,2,false) h683 u0 (by decide)
  have u2 := propagate (12,8,false) h695 u1 (by decide)
  have u3 := propagate (12,9,false) h696 u2 (by decide)
  have u4 := propagate (12,13,false) h699 u3 (by decide)
  have u5 := propagate (9,6,true) h798 u4 (by decide)
  exact conflict h824 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d833 (e : ℕ → ℕ)
    (h742 : Sat e c742)
    (h750 : Sat e c750)
    (h763 : Sat e c763)
    (h769 : Sat e c769)
    (h770 : Sat e c770)
    (h772 : Sat e c772)
    (h773 : Sat e c773)
    (h805 : Sat e c805)
    : Sat e c833 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,2,false) h742 u0 (by decide)
  have u2 := propagate (13,4,false) h750 u1 (by decide)
  have u3 := propagate (13,6,false) h763 u2 (by decide)
  have u4 := propagate (13,8,false) h769 u3 (by decide)
  have u5 := propagate (13,9,false) h770 u4 (by decide)
  have u6 := propagate (13,11,false) h772 u5 (by decide)
  have u7 := propagate (13,12,false) h773 u6 (by decide)
  exact conflict h805 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d834 (e : ℕ → ℕ)
    (h689 : Sat e c689)
    (h719 : Sat e c719)
    (h722 : Sat e c722)
    (h726 : Sat e c726)
    (h798 : Sat e c798)
    (h824 : Sat e c824)
    : Sat e c834 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (12,2,false) h689 u0 (by decide)
  have u2 := propagate (12,8,false) h719 u1 (by decide)
  have u3 := propagate (12,9,false) h722 u2 (by decide)
  have u4 := propagate (12,13,false) h726 u3 (by decide)
  have u5 := propagate (9,6,true) h798 u4 (by decide)
  exact conflict h824 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d835 (e : ℕ → ℕ)
    (h745 : Sat e c745)
    (h753 : Sat e c753)
    (h766 : Sat e c766)
    (h775 : Sat e c775)
    (h778 : Sat e c778)
    (h781 : Sat e c781)
    (h782 : Sat e c782)
    (h805 : Sat e c805)
    : Sat e c835 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,2,false) h745 u0 (by decide)
  have u2 := propagate (13,4,false) h753 u1 (by decide)
  have u3 := propagate (13,6,false) h766 u2 (by decide)
  have u4 := propagate (13,8,false) h775 u3 (by decide)
  have u5 := propagate (13,9,false) h778 u4 (by decide)
  have u6 := propagate (13,11,false) h781 u5 (by decide)
  have u7 := propagate (13,12,false) h782 u6 (by decide)
  exact conflict h805 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d836 (e : ℕ → ℕ)
    (h531 : Sat e c531)
    (h558 : Sat e c558)
    (h559 : Sat e c559)
    (h678 : Sat e c678)
    (h679 : Sat e c679)
    (h789 : Sat e c789)
    (h798 : Sat e c798)
    (h807 : Sat e c807)
    (h824 : Sat e c824)
    (h825 : Sat e c825)
    (h826 : Sat e c826)
    (h827 : Sat e c827)
    (h828 : Sat e c828)
    (h829 : Sat e c829)
    (h830 : Sat e c830)
    (h831 : Sat e c831)
    (h833 : Sat e c833)
    (h834 : Sat e c834)
    (h835 : Sat e c835)
    : Sat e c836 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,13,true) h807 u0 (by decide)
  have u2 := propagate (9,4,false) h531 u1 (by decide)
  have u3 := propagate (9,6,false) h824 u2 (by decide)
  have u4 := propagate (9,11,false) h558 u3 (by decide)
  have u5 := propagate (9,12,false) h559 u4 (by decide)
  have u6 := propagate (12,10,false) h834 u5 (by decide)
  have u7 := propagate (13,1,false) h828 u6 (by decide)
  have u8 := propagate (13,5,false) h827 u7 (by decide)
  have u9 := propagate (13,7,false) h833 u8 (by decide)
  have u10 := propagate (13,10,false) h835 u9 (by decide)
  have u11 := propagate (12,2,false) h825 u10 (by decide)
  have u12 := propagate (9,0,false) h829 u11 (by decide)
  have u13 := propagate (12,3,false) h831 u12 (by decide)
  have u14 := propagate (12,5,false) h826 u13 (by decide)
  have u15 := propagate (12,1,true) h789 u14 (by decide)
  have u16 := propagate (12,8,false) h678 u15 (by decide)
  have u17 := propagate (12,9,false) h679 u16 (by decide)
  have u18 := propagate (12,13,false) h830 u17 (by decide)
  exact conflict h798 u18 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d837 (e : ℕ → ℕ)
    (h617 : Sat e c617)
    (h627 : Sat e c627)
    (h812 : Sat e c812)
    (h816 : Sat e c816)
    (h824 : Sat e c824)
    : Sat e c837 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,6,false) h824 u0 (by decide)
  have u2 := propagate (11,1,true) h816 u1 (by decide)
  have u3 := propagate (11,0,false) h617 u2 (by decide)
  have u4 := propagate (11,2,false) h627 u3 (by decide)
  exact conflict h812 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d838 (e : ℕ → ℕ)
    (h526 : Sat e c526)
    (h547 : Sat e c547)
    (h548 : Sat e c548)
    (h549 : Sat e c549)
    (h621 : Sat e c621)
    (h638 : Sat e c638)
    (h747 : Sat e c747)
    (h777 : Sat e c777)
    (h780 : Sat e c780)
    (h790 : Sat e c790)
    (h792 : Sat e c792)
    (h824 : Sat e c824)
    (h828 : Sat e c828)
    (h829 : Sat e c829)
    (h836 : Sat e c836)
    (h837 : Sat e c837)
    : Sat e c838 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,7,true) h836 u0 (by decide)
  have u2 := propagate (9,4,false) h526 u1 (by decide)
  have u3 := propagate (9,6,false) h824 u2 (by decide)
  have u4 := propagate (9,11,false) h547 u3 (by decide)
  have u5 := propagate (9,13,false) h549 u4 (by decide)
  have u6 := propagate (9,0,false) h829 u5 (by decide)
  have u7 := propagate (9,12,false) h548 u6 (by decide)
  have u8 := propagate (13,1,false) h828 u7 (by decide)
  have u9 := propagate (13,12,true) h792 u8 (by decide)
  have u10 := propagate (13,2,false) h747 u9 (by decide)
  have u11 := propagate (13,8,false) h777 u10 (by decide)
  have u12 := propagate (13,9,false) h780 u11 (by decide)
  have u13 := propagate (11,5,true) h837 u12 (by decide)
  have u14 := propagate (11,0,false) h621 u13 (by decide)
  have u15 := propagate (11,2,false) h638 u14 (by decide)
  exact conflict h790 u15 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d839 (e : ℕ → ℕ)
    (h632 : Sat e c632)
    (h658 : Sat e c658)
    (h667 : Sat e c667)
    (h668 : Sat e c668)
    (h816 : Sat e c816)
    : Sat e c839 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (11,1,false) h632 u0 (by decide)
  have u2 := propagate (11,5,false) h658 u1 (by decide)
  have u3 := propagate (11,10,false) h667 u2 (by decide)
  have u4 := propagate (11,13,false) h668 u3 (by decide)
  exact conflict h816 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d840 (e : ℕ → ℕ)
    (h526 : Sat e c526)
    (h547 : Sat e c547)
    (h548 : Sat e c548)
    (h617 : Sat e c617)
    (h627 : Sat e c627)
    (h633 : Sat e c633)
    (h747 : Sat e c747)
    (h777 : Sat e c777)
    (h780 : Sat e c780)
    (h790 : Sat e c790)
    (h792 : Sat e c792)
    (h816 : Sat e c816)
    (h824 : Sat e c824)
    (h828 : Sat e c828)
    (h829 : Sat e c829)
    (h836 : Sat e c836)
    (h839 : Sat e c839)
    : Sat e c840 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,7,true) h836 u0 (by decide)
  have u2 := propagate (9,4,false) h526 u1 (by decide)
  have u3 := propagate (9,6,false) h824 u2 (by decide)
  have u4 := propagate (9,11,false) h547 u3 (by decide)
  have u5 := propagate (9,0,false) h829 u4 (by decide)
  have u6 := propagate (9,12,false) h548 u5 (by decide)
  have u7 := propagate (13,1,false) h828 u6 (by decide)
  have u8 := propagate (13,12,true) h792 u7 (by decide)
  have u9 := propagate (13,2,false) h747 u8 (by decide)
  have u10 := propagate (13,8,false) h777 u9 (by decide)
  have u11 := propagate (13,9,false) h780 u10 (by decide)
  have u12 := propagate (11,1,true) h816 u11 (by decide)
  have u13 := propagate (11,0,false) h617 u12 (by decide)
  have u14 := propagate (11,2,false) h627 u13 (by decide)
  have u15 := propagate (11,8,false) h839 u14 (by decide)
  have u16 := propagate (11,9,false) h633 u15 (by decide)
  exact conflict h790 u16 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d841 (e : ℕ → ℕ)
    (h526 : Sat e c526)
    (h547 : Sat e c547)
    (h549 : Sat e c549)
    (h626 : Sat e c626)
    (h643 : Sat e c643)
    (h668 : Sat e c668)
    (h670 : Sat e c670)
    (h812 : Sat e c812)
    (h824 : Sat e c824)
    (h836 : Sat e c836)
    (h840 : Sat e c840)
    : Sat e c841 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,7,true) h836 u0 (by decide)
  have u2 := propagate (9,4,false) h526 u1 (by decide)
  have u3 := propagate (9,6,false) h824 u2 (by decide)
  have u4 := propagate (9,11,false) h547 u3 (by decide)
  have u5 := propagate (9,13,false) h549 u4 (by decide)
  have u6 := propagate (11,13,true) h840 u5 (by decide)
  have u7 := propagate (11,0,false) h626 u6 (by decide)
  have u8 := propagate (11,2,false) h643 u7 (by decide)
  have u9 := propagate (11,8,false) h668 u8 (by decide)
  have u10 := propagate (11,9,false) h670 u9 (by decide)
  exact conflict h812 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d842 (e : ℕ → ℕ)
    (h526 : Sat e c526)
    (h547 : Sat e c547)
    (h625 : Sat e c625)
    (h642 : Sat e c642)
    (h667 : Sat e c667)
    (h669 : Sat e c669)
    (h671 : Sat e c671)
    (h790 : Sat e c790)
    (h824 : Sat e c824)
    (h836 : Sat e c836)
    : Sat e c842 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,7,true) h836 u0 (by decide)
  have u2 := propagate (9,4,false) h526 u1 (by decide)
  have u3 := propagate (9,6,false) h824 u2 (by decide)
  have u4 := propagate (9,11,false) h547 u3 (by decide)
  have u5 := propagate (11,0,false) h625 u4 (by decide)
  have u6 := propagate (11,2,false) h642 u5 (by decide)
  have u7 := propagate (11,8,false) h667 u6 (by decide)
  have u8 := propagate (11,9,false) h669 u7 (by decide)
  have u9 := propagate (11,13,false) h671 u8 (by decide)
  exact conflict h790 u9 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d844 (e : ℕ → ℕ)
    (h43 : Sat e c43)
    (h54 : Sat e c54)
    (h797 : Sat e c797)
    : Sat e c844 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,7,false) h43 u0 (by decide)
  have u2 := propagate (0,13,false) h54 u1 (by decide)
  exact conflict h797 u2 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d845 (e : ℕ → ℕ)
    (h35 : Sat e c35)
    (h44 : Sat e c44)
    (h806 : Sat e c806)
    : Sat e c845 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,6,false) h35 u0 (by decide)
  have u2 := propagate (0,12,false) h44 u1 (by decide)
  exact conflict h806 u2 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d846 (e : ℕ → ℕ)
    (h40 : Sat e c40)
    (h55 : Sat e c55)
    (h797 : Sat e c797)
    (h806 : Sat e c806)
    (h844 : Sat e c844)
    (h845 : Sat e c845)
    : Sat e c846 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,11,false) h844 u0 (by decide)
  have u2 := propagate (0,7,false) h845 u1 (by decide)
  have u3 := propagate (0,13,true) h797 u2 (by decide)
  have u4 := propagate (0,6,false) h40 u3 (by decide)
  have u5 := propagate (0,12,false) h55 u4 (by decide)
  exact conflict h806 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d848 (e : ℕ → ℕ)
    (h190 : Sat e c190)
    (h197 : Sat e c197)
    (h203 : Sat e c203)
    (h210 : Sat e c210)
    (h211 : Sat e c211)
    (h212 : Sat e c212)
    (h213 : Sat e c213)
    (h822 : Sat e c822)
    : Sat e c848 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,5,false) h190 u0 (by decide)
  have u2 := propagate (3,6,false) h197 u1 (by decide)
  have u3 := propagate (3,7,false) h203 u2 (by decide)
  have u4 := propagate (3,10,false) h210 u3 (by decide)
  have u5 := propagate (3,11,false) h211 u4 (by decide)
  have u6 := propagate (3,12,false) h212 u5 (by decide)
  have u7 := propagate (3,13,false) h213 u6 (by decide)
  exact conflict h822 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d851 (e : ℕ → ℕ)
    (h125 : Sat e c125)
    (h140 : Sat e c140)
    (h147 : Sat e c147)
    (h149 : Sat e c149)
    (h152 : Sat e c152)
    (h811 : Sat e c811)
    : Sat e c851 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,3,false) h125 u0 (by decide)
  have u2 := propagate (2,5,false) h140 u1 (by decide)
  have u3 := propagate (2,7,false) h147 u2 (by decide)
  have u4 := propagate (2,10,false) h149 u3 (by decide)
  have u5 := propagate (2,13,false) h152 u4 (by decide)
  exact conflict h811 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d852 (e : ℕ → ℕ)
    (h202 : Sat e c202)
    (h217 : Sat e c217)
    (h223 : Sat e c223)
    (h795 : Sat e c795)
    (h851 : Sat e c851)
    : Sat e c852 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,6,false) h202 u0 (by decide)
  have u2 := propagate (3,9,false) h217 u1 (by decide)
  have u3 := propagate (3,12,false) h223 u2 (by decide)
  have u4 := propagate (2,6,true) h795 u3 (by decide)
  exact conflict h851 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d853 (e : ℕ → ℕ)
    (h188 : Sat e c188)
    (h191 : Sat e c191)
    (h194 : Sat e c194)
    (h795 : Sat e c795)
    (h808 : Sat e c808)
    (h851 : Sat e c851)
    (h852 : Sat e c852)
    : Sat e c853 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,6,false) h851 u0 (by decide)
  have u2 := propagate (3,13,false) h852 u1 (by decide)
  have u3 := propagate (3,5,true) h808 u2 (by decide)
  have u4 := propagate (3,6,false) h188 u3 (by decide)
  have u5 := propagate (3,9,false) h191 u4 (by decide)
  have u6 := propagate (3,12,false) h194 u5 (by decide)
  exact conflict h795 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d854 (e : ℕ → ℕ)
    (h193 : Sat e c193)
    (h222 : Sat e c222)
    (h808 : Sat e c808)
    (h853 : Sat e c853)
    : Sat e c854 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,11,true) h853 u0 (by decide)
  have u2 := propagate (3,5,false) h193 u1 (by decide)
  have u3 := propagate (3,13,false) h222 u2 (by decide)
  exact conflict h808 u3 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d855 (e : ℕ → ℕ)
    (h199 : Sat e c199)
    (h214 : Sat e c214)
    (h218 : Sat e c218)
    (h219 : Sat e c219)
    (h795 : Sat e c795)
    (h851 : Sat e c851)
    : Sat e c855 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,6,false) h199 u0 (by decide)
  have u2 := propagate (3,9,false) h214 u1 (by decide)
  have u3 := propagate (3,11,false) h218 u2 (by decide)
  have u4 := propagate (3,12,false) h219 u3 (by decide)
  have u5 := propagate (2,6,true) h795 u4 (by decide)
  exact conflict h851 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d856 (e : ℕ → ℕ)
    (h507 : Sat e c507)
    (h524 : Sat e c524)
    (h532 : Sat e c532)
    (h536 : Sat e c536)
    (h537 : Sat e c537)
    (h792 : Sat e c792)
    (h828 : Sat e c828)
    : Sat e c856 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,0,false) h507 u0 (by decide)
  have u2 := propagate (9,4,false) h524 u1 (by decide)
  have u3 := propagate (9,6,false) h532 u2 (by decide)
  have u4 := propagate (9,11,false) h536 u3 (by decide)
  have u5 := propagate (9,12,false) h537 u4 (by decide)
  have u6 := propagate (13,1,true) h792 u5 (by decide)
  exact conflict h828 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d857 (e : ℕ → ℕ)
    (h524 : Sat e c524)
    (h526 : Sat e c526)
    (h528 : Sat e c528)
    (h531 : Sat e c531)
    (h807 : Sat e c807)
    : Sat e c857 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,5,false) h524 u0 (by decide)
  have u2 := propagate (9,7,false) h526 u1 (by decide)
  have u3 := propagate (9,10,false) h528 u2 (by decide)
  have u4 := propagate (9,13,false) h531 u3 (by decide)
  exact conflict h807 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d858 (e : ℕ → ℕ)
    (h739 : Sat e c739)
    (h751 : Sat e c751)
    (h752 : Sat e c752)
    (h854 : Sat e c854)
    (h855 : Sat e c855)
    : Sat e c858 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,2,false) h739 u0 (by decide)
  have u2 := propagate (13,8,false) h751 u1 (by decide)
  have u3 := propagate (13,9,false) h752 u2 (by decide)
  have u4 := propagate (3,10,true) h854 u3 (by decide)
  exact conflict h855 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d859 (e : ℕ → ℕ)
    (h509 : Sat e c509)
    (h526 : Sat e c526)
    (h539 : Sat e c539)
    (h547 : Sat e c547)
    (h548 : Sat e c548)
    (h792 : Sat e c792)
    (h828 : Sat e c828)
    : Sat e c859 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,0,false) h509 u0 (by decide)
  have u2 := propagate (9,4,false) h526 u1 (by decide)
  have u3 := propagate (9,6,false) h539 u2 (by decide)
  have u4 := propagate (9,11,false) h547 u3 (by decide)
  have u5 := propagate (9,12,false) h548 u4 (by decide)
  have u6 := propagate (13,1,true) h792 u5 (by decide)
  exact conflict h828 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d860 (e : ℕ → ℕ)
    (h554 : Sat e c554)
    (h555 : Sat e c555)
    (h792 : Sat e c792)
    (h824 : Sat e c824)
    (h828 : Sat e c828)
    (h829 : Sat e c829)
    (h836 : Sat e c836)
    (h857 : Sat e c857)
    (h859 : Sat e c859)
    : Sat e c860 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,0,false) h829 u0 (by decide)
  have u2 := propagate (9,4,false) h857 u1 (by decide)
  have u3 := propagate (9,6,false) h824 u2 (by decide)
  have u4 := propagate (9,7,false) h859 u3 (by decide)
  have u5 := propagate (9,10,true) h836 u4 (by decide)
  have u6 := propagate (9,11,false) h554 u5 (by decide)
  have u7 := propagate (9,12,false) h555 u6 (by decide)
  have u8 := propagate (13,1,false) h828 u7 (by decide)
  exact conflict h792 u8 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d861 (e : ℕ → ℕ)
    (h196 : Sat e c196)
    (h204 : Sat e c204)
    (h207 : Sat e c207)
    (h795 : Sat e c795)
    (h851 : Sat e c851)
    : Sat e c861 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,6,false) h196 u0 (by decide)
  have u2 := propagate (3,9,false) h204 u1 (by decide)
  have u3 := propagate (3,12,false) h207 u2 (by decide)
  have u4 := propagate (2,6,true) h795 u3 (by decide)
  exact conflict h851 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d863 (e : ℕ → ℕ)
    (h191 : Sat e c191)
    (h795 : Sat e c795)
    (h822 : Sat e c822)
    (h851 : Sat e c851)
    (h852 : Sat e c852)
    (h855 : Sat e c855)
    (h861 : Sat e c861)
    : Sat e c863 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,7,false) h861 u0 (by decide)
  have u2 := propagate (3,10,false) h855 u1 (by decide)
  have u3 := propagate (3,13,false) h852 u2 (by decide)
  have u4 := propagate (3,5,true) h822 u3 (by decide)
  have u5 := propagate (2,6,false) h851 u4 (by decide)
  have u6 := propagate (3,9,true) h795 u5 (by decide)
  exact conflict h191 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d864 (e : ℕ → ℕ)
    (h238 : Sat e c238)
    (h259 : Sat e c259)
    (h266 : Sat e c266)
    (h267 : Sat e c267)
    (h268 : Sat e c268)
    (h269 : Sat e c269)
    (h821 : Sat e c821)
    : Sat e c864 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,1,false) h238 u0 (by decide)
  have u2 := propagate (4,7,false) h259 u1 (by decide)
  have u3 := propagate (4,10,false) h266 u2 (by decide)
  have u4 := propagate (4,11,false) h267 u3 (by decide)
  have u5 := propagate (4,12,false) h268 u4 (by decide)
  have u6 := propagate (4,13,false) h269 u5 (by decide)
  exact conflict h821 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d865 (e : ℕ → ℕ)
    (h469 : Sat e c469)
    (h471 : Sat e c471)
    (h473 : Sat e c473)
    (h474 : Sat e c474)
    (h785 : Sat e c785)
    : Sat e c865 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (8,6,false) h469 u0 (by decide)
  have u2 := propagate (8,9,false) h471 u1 (by decide)
  have u3 := propagate (8,11,false) h473 u2 (by decide)
  have u4 := propagate (8,12,false) h474 u3 (by decide)
  exact conflict h785 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d866 (e : ℕ → ℕ)
    (h154 : Sat e c154)
    (h164 : Sat e c164)
    (h803 : Sat e c803)
    : Sat e c866 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,7,false) h154 u0 (by decide)
  have u2 := propagate (2,13,false) h164 u1 (by decide)
  exact conflict h803 u2 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d867 (e : ℕ → ℕ)
    (h141 : Sat e c141)
    (h146 : Sat e c146)
    (h673 : Sat e c673)
    (h683 : Sat e c683)
    (h684 : Sat e c684)
    (h688 : Sat e c688)
    (h794 : Sat e c794)
    (h800 : Sat e c800)
    (h803 : Sat e c803)
    (h851 : Sat e c851)
    (h865 : Sat e c865)
    (h866 : Sat e c866)
    : Sat e c867 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,6,false) h851 u0 (by decide)
  have u2 := propagate (12,2,true) h794 u1 (by decide)
  have u3 := propagate (12,1,false) h673 u2 (by decide)
  have u4 := propagate (12,3,false) h683 u3 (by decide)
  have u5 := propagate (12,4,false) h684 u4 (by decide)
  have u6 := propagate (12,9,false) h688 u5 (by decide)
  have u7 := propagate (2,10,false) h866 u6 (by decide)
  have u8 := propagate (8,4,false) h865 u7 (by decide)
  have u9 := propagate (2,5,true) h800 u8 (by decide)
  have u10 := propagate (2,7,false) h141 u9 (by decide)
  have u11 := propagate (2,13,false) h146 u10 (by decide)
  exact conflict h803 u11 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d868 (e : ℕ → ℕ)
    (h684 : Sat e c684)
    (h700 : Sat e c700)
    (h702 : Sat e c702)
    (h703 : Sat e c703)
    (h704 : Sat e c704)
    (h817 : Sat e c817)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    : Sat e c868 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,6,false) h824 u1 (by decide)
  have u3 := propagate (12,2,false) h684 u2 (by decide)
  have u4 := propagate (12,5,false) h700 u3 (by decide)
  have u5 := propagate (12,8,false) h702 u4 (by decide)
  have u6 := propagate (12,9,false) h703 u5 (by decide)
  have u7 := propagate (12,10,false) h704 u6 (by decide)
  exact conflict h817 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d869 (e : ℕ → ℕ)
    (h236 : Sat e c236)
    (h252 : Sat e c252)
    (h255 : Sat e c255)
    (h256 : Sat e c256)
    (h257 : Sat e c257)
    (h258 : Sat e c258)
    (h821 : Sat e c821)
    : Sat e c869 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,1,false) h236 u0 (by decide)
  have u2 := propagate (4,7,false) h252 u1 (by decide)
  have u3 := propagate (4,10,false) h255 u2 (by decide)
  have u4 := propagate (4,11,false) h256 u3 (by decide)
  have u5 := propagate (4,12,false) h257 u4 (by decide)
  have u6 := propagate (4,13,false) h258 u5 (by decide)
  exact conflict h821 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d872 (e : ℕ → ℕ)
    (h124 : Sat e c124)
    (h125 : Sat e c125)
    (h128 : Sat e c128)
    (h800 : Sat e c800)
    : Sat e c872 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,5,false) h124 u0 (by decide)
  have u2 := propagate (2,6,false) h125 u1 (by decide)
  have u3 := propagate (2,10,false) h128 u2 (by decide)
  exact conflict h800 u3 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d873 (e : ℕ → ℕ)
    (h538 : Sat e c538)
    (h549 : Sat e c549)
    (h556 : Sat e c556)
    (h836 : Sat e c836)
    : Sat e c873 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,5,false) h538 u0 (by decide)
  have u2 := propagate (9,7,false) h549 u1 (by decide)
  have u3 := propagate (9,10,false) h556 u2 (by decide)
  exact conflict h836 u3 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d875 (e : ℕ → ℕ)
    (h537 : Sat e c537)
    (h548 : Sat e c548)
    (h555 : Sat e c555)
    (h559 : Sat e c559)
    (h807 : Sat e c807)
    : Sat e c875 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,5,false) h537 u0 (by decide)
  have u2 := propagate (9,7,false) h548 u1 (by decide)
  have u3 := propagate (9,10,false) h555 u2 (by decide)
  have u4 := propagate (9,13,false) h559 u3 (by decide)
  exact conflict h807 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d876 (e : ℕ → ℕ)
    (h547 : Sat e c547)
    (h817 : Sat e c817)
    (h824 : Sat e c824)
    (h826 : Sat e c826)
    (h834 : Sat e c834)
    (h836 : Sat e c836)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    : Sat e c876 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,6,false) h824 u1 (by decide)
  have u3 := propagate (9,7,true) h836 u2 (by decide)
  have u4 := propagate (9,11,false) h547 u3 (by decide)
  have u5 := propagate (9,12,false) h875 u4 (by decide)
  have u6 := propagate (9,13,false) h873 u5 (by decide)
  have u7 := propagate (12,5,false) h826 u6 (by decide)
  have u8 := propagate (12,10,false) h834 u7 (by decide)
  exact conflict h817 u8 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d877 (e : ℕ → ℕ)
    (h225 : Sat e c225)
    (h235 : Sat e c235)
    (h237 : Sat e c237)
    (h238 : Sat e c238)
    (h239 : Sat e c239)
    (h241 : Sat e c241)
    (h242 : Sat e c242)
    (h804 : Sat e c804)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    : Sat e c877 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,0,false) h225 u0 (by decide)
  have u2 := propagate (4,2,false) h235 u1 (by decide)
  have u3 := propagate (4,7,false) h237 u2 (by decide)
  have u4 := propagate (4,8,false) h238 u3 (by decide)
  have u5 := propagate (4,9,false) h239 u4 (by decide)
  have u6 := propagate (4,11,false) h241 u5 (by decide)
  have u7 := propagate (4,12,false) h242 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,13,false) h873 u8 (by decide)
  exact conflict h804 u9 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d878 (e : ℕ → ℕ)
    (h231 : Sat e c231)
    (h248 : Sat e c248)
    (h261 : Sat e c261)
    (h266 : Sat e c266)
    (h270 : Sat e c270)
    (h796 : Sat e c796)
    (h804 : Sat e c804)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h877 : Sat e c877)
    : Sat e c878 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,1,false) h877 u0 (by decide)
  have u2 := propagate (4,10,true) h796 u1 (by decide)
  have u3 := propagate (4,0,false) h231 u2 (by decide)
  have u4 := propagate (4,2,false) h248 u3 (by decide)
  have u5 := propagate (4,7,false) h261 u4 (by decide)
  have u6 := propagate (4,8,false) h266 u5 (by decide)
  have u7 := propagate (4,9,false) h270 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,13,false) h873 u8 (by decide)
  exact conflict h804 u9 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d879 (e : ℕ → ℕ)
    (h297 : Sat e c297)
    (h312 : Sat e c312)
    (h318 : Sat e c318)
    (h334 : Sat e c334)
    (h802 : Sat e c802)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    : Sat e c879 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (5,1,false) h297 u0 (by decide)
  have u2 := propagate (5,3,false) h312 u1 (by decide)
  have u3 := propagate (5,4,false) h318 u2 (by decide)
  have u4 := propagate (5,13,false) h334 u3 (by decide)
  have u5 := propagate (9,4,false) h857 u4 (by decide)
  have u6 := propagate (9,6,false) h824 u5 (by decide)
  have u7 := propagate (9,13,false) h873 u6 (by decide)
  exact conflict h802 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d880 (e : ℕ → ℕ)
    (h561 : Sat e c561)
    (h571 : Sat e c571)
    (h572 : Sat e c572)
    (h573 : Sat e c573)
    (h574 : Sat e c574)
    (h575 : Sat e c575)
    (h576 : Sat e c576)
    (h577 : Sat e c577)
    (h578 : Sat e c578)
    (h579 : Sat e c579)
    (h786 : Sat e c786)
    : Sat e c880 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (10,0,false) h561 u0 (by decide)
  have u2 := propagate (10,2,false) h571 u1 (by decide)
  have u3 := propagate (10,3,false) h572 u2 (by decide)
  have u4 := propagate (10,6,false) h573 u3 (by decide)
  have u5 := propagate (10,7,false) h574 u4 (by decide)
  have u6 := propagate (10,8,false) h575 u5 (by decide)
  have u7 := propagate (10,9,false) h576 u6 (by decide)
  have u8 := propagate (10,11,false) h577 u7 (by decide)
  have u9 := propagate (10,12,false) h578 u8 (by decide)
  have u10 := propagate (10,13,false) h579 u9 (by decide)
  exact conflict h786 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d882 (e : ℕ → ℕ)
    (h339 : Sat e c339)
    (h356 : Sat e c356)
    (h365 : Sat e c365)
    (h366 : Sat e c366)
    (h367 : Sat e c367)
    (h368 : Sat e c368)
    (h369 : Sat e c369)
    (h801 : Sat e c801)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    : Sat e c882 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (6,0,false) h339 u0 (by decide)
  have u2 := propagate (6,2,false) h356 u1 (by decide)
  have u3 := propagate (6,5,false) h365 u2 (by decide)
  have u4 := propagate (6,8,false) h366 u3 (by decide)
  have u5 := propagate (6,9,false) h367 u4 (by decide)
  have u6 := propagate (6,10,false) h368 u5 (by decide)
  have u7 := propagate (6,12,false) h369 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,6,false) h824 u8 (by decide)
  have u10 := propagate (9,13,false) h873 u9 (by decide)
  exact conflict h801 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d884 (e : ℕ → ℕ)
    (h340 : Sat e c340)
    (h357 : Sat e c357)
    (h371 : Sat e c371)
    (h372 : Sat e c372)
    (h373 : Sat e c373)
    (h374 : Sat e c374)
    (h375 : Sat e c375)
    (h801 : Sat e c801)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    : Sat e c884 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (6,0,false) h340 u0 (by decide)
  have u2 := propagate (6,2,false) h357 u1 (by decide)
  have u3 := propagate (6,5,false) h371 u2 (by decide)
  have u4 := propagate (6,8,false) h372 u3 (by decide)
  have u5 := propagate (6,9,false) h373 u4 (by decide)
  have u6 := propagate (6,10,false) h374 u5 (by decide)
  have u7 := propagate (6,12,false) h375 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,6,false) h824 u8 (by decide)
  have u10 := propagate (9,13,false) h873 u9 (by decide)
  exact conflict h801 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d885 (e : ℕ → ℕ)
    (h536 : Sat e c536)
    (h547 : Sat e c547)
    (h554 : Sat e c554)
    (h558 : Sat e c558)
    (h807 : Sat e c807)
    : Sat e c885 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,5,false) h536 u0 (by decide)
  have u2 := propagate (9,7,false) h547 u1 (by decide)
  have u3 := propagate (9,10,false) h554 u2 (by decide)
  have u4 := propagate (9,13,false) h558 u3 (by decide)
  exact conflict h807 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d889 (e : ℕ → ℕ)
    (h346 : Sat e c346)
    (h363 : Sat e c363)
    (h381 : Sat e c381)
    (h385 : Sat e c385)
    (h388 : Sat e c388)
    (h390 : Sat e c390)
    (h391 : Sat e c391)
    (h801 : Sat e c801)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    : Sat e c889 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (6,0,false) h346 u0 (by decide)
  have u2 := propagate (6,2,false) h363 u1 (by decide)
  have u3 := propagate (6,5,false) h381 u2 (by decide)
  have u4 := propagate (6,8,false) h385 u3 (by decide)
  have u5 := propagate (6,9,false) h388 u4 (by decide)
  have u6 := propagate (6,10,false) h390 u5 (by decide)
  have u7 := propagate (6,12,false) h391 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,6,false) h824 u8 (by decide)
  have u10 := propagate (9,13,false) h873 u9 (by decide)
  exact conflict h801 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d890 (e : ℕ → ℕ)
    (h337 : Sat e c337)
    (h347 : Sat e c347)
    (h350 : Sat e c350)
    (h351 : Sat e c351)
    (h352 : Sat e c352)
    (h353 : Sat e c353)
    (h354 : Sat e c354)
    (h801 : Sat e c801)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    : Sat e c890 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (6,0,false) h337 u0 (by decide)
  have u2 := propagate (6,2,false) h347 u1 (by decide)
  have u3 := propagate (6,5,false) h350 u2 (by decide)
  have u4 := propagate (6,8,false) h351 u3 (by decide)
  have u5 := propagate (6,9,false) h352 u4 (by decide)
  have u6 := propagate (6,10,false) h353 u5 (by decide)
  have u7 := propagate (6,12,false) h354 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,6,false) h824 u8 (by decide)
  have u10 := propagate (9,13,false) h873 u9 (by decide)
  exact conflict h801 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d892 (e : ℕ → ℕ)
    (h284 : Sat e c284)
    (h301 : Sat e c301)
    (h308 : Sat e c308)
    (h315 : Sat e c315)
    (h316 : Sat e c316)
    (h317 : Sat e c317)
    (h318 : Sat e c318)
    (h319 : Sat e c319)
    (h320 : Sat e c320)
    (h784 : Sat e c784)
    (h880 : Sat e c880)
    : Sat e c892 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (5,0,false) h284 u0 (by decide)
  have u2 := propagate (5,2,false) h301 u1 (by decide)
  have u3 := propagate (5,3,false) h308 u2 (by decide)
  have u4 := propagate (5,8,false) h315 u3 (by decide)
  have u5 := propagate (5,9,false) h316 u4 (by decide)
  have u6 := propagate (5,10,false) h317 u5 (by decide)
  have u7 := propagate (5,11,false) h318 u6 (by decide)
  have u8 := propagate (5,12,false) h319 u7 (by decide)
  have u9 := propagate (5,13,false) h320 u8 (by decide)
  have u10 := propagate (10,1,true) h784 u9 (by decide)
  exact conflict h880 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d893 (e : ℕ → ℕ)
    (h281 : Sat e c281)
    (h291 : Sat e c291)
    (h294 : Sat e c294)
    (h295 : Sat e c295)
    (h296 : Sat e c296)
    (h298 : Sat e c298)
    (h784 : Sat e c784)
    (h802 : Sat e c802)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h879 : Sat e c879)
    (h880 : Sat e c880)
    (h892 : Sat e c892)
    : Sat e c893 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (5,4,false) h892 u0 (by decide)
  have u2 := propagate (9,4,false) h857 u1 (by decide)
  have u3 := propagate (9,6,false) h824 u2 (by decide)
  have u4 := propagate (9,13,false) h873 u3 (by decide)
  have u5 := propagate (5,1,true) h802 u4 (by decide)
  have u6 := propagate (5,0,false) h281 u5 (by decide)
  have u7 := propagate (5,2,false) h291 u6 (by decide)
  have u8 := propagate (5,8,false) h294 u7 (by decide)
  have u9 := propagate (5,9,false) h295 u8 (by decide)
  have u10 := propagate (5,10,false) h296 u9 (by decide)
  have u11 := propagate (5,11,false) h879 u10 (by decide)
  have u12 := propagate (5,12,false) h298 u11 (by decide)
  have u13 := propagate (10,1,false) h880 u12 (by decide)
  exact conflict h784 u13 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d895 (e : ℕ → ℕ)
    (h393 : Sat e c393)
    (h403 : Sat e c403)
    (h404 : Sat e c404)
    (h406 : Sat e c406)
    (h410 : Sat e c410)
    (h411 : Sat e c411)
    (h818 : Sat e c818)
    (h824 : Sat e c824)
    (h829 : Sat e c829)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    : Sat e c895 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (7,1,false) h393 u0 (by decide)
  have u2 := propagate (7,3,false) h403 u1 (by decide)
  have u3 := propagate (7,4,false) h404 u2 (by decide)
  have u4 := propagate (7,6,false) h406 u3 (by decide)
  have u5 := propagate (7,11,false) h410 u4 (by decide)
  have u6 := propagate (7,12,false) h411 u5 (by decide)
  have u7 := propagate (9,0,false) h829 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,6,false) h824 u8 (by decide)
  have u10 := propagate (9,11,false) h885 u9 (by decide)
  have u11 := propagate (9,12,false) h875 u10 (by decide)
  have u12 := propagate (9,13,false) h873 u11 (by decide)
  exact conflict h818 u12 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d897 (e : ℕ → ℕ)
    (h400 : Sat e c400)
    (h417 : Sat e c417)
    (h424 : Sat e c424)
    (h435 : Sat e c435)
    (h445 : Sat e c445)
    (h446 : Sat e c446)
    (h818 : Sat e c818)
    (h824 : Sat e c824)
    (h829 : Sat e c829)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    : Sat e c897 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (7,1,false) h400 u0 (by decide)
  have u2 := propagate (7,3,false) h417 u1 (by decide)
  have u3 := propagate (7,4,false) h424 u2 (by decide)
  have u4 := propagate (7,6,false) h435 u3 (by decide)
  have u5 := propagate (7,11,false) h445 u4 (by decide)
  have u6 := propagate (7,12,false) h446 u5 (by decide)
  have u7 := propagate (9,0,false) h829 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,6,false) h824 u8 (by decide)
  have u10 := propagate (9,11,false) h885 u9 (by decide)
  have u11 := propagate (9,12,false) h875 u10 (by decide)
  have u12 := propagate (9,13,false) h873 u11 (by decide)
  exact conflict h818 u12 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d899 (e : ℕ → ℕ)
    (h398 : Sat e c398)
    (h415 : Sat e c415)
    (h422 : Sat e c422)
    (h433 : Sat e c433)
    (h440 : Sat e c440)
    (h441 : Sat e c441)
    (h818 : Sat e c818)
    (h824 : Sat e c824)
    (h829 : Sat e c829)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    : Sat e c899 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (7,1,false) h398 u0 (by decide)
  have u2 := propagate (7,3,false) h415 u1 (by decide)
  have u3 := propagate (7,4,false) h422 u2 (by decide)
  have u4 := propagate (7,6,false) h433 u3 (by decide)
  have u5 := propagate (7,11,false) h440 u4 (by decide)
  have u6 := propagate (7,12,false) h441 u5 (by decide)
  have u7 := propagate (9,0,false) h829 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,6,false) h824 u8 (by decide)
  have u10 := propagate (9,11,false) h885 u9 (by decide)
  have u11 := propagate (9,12,false) h875 u10 (by decide)
  have u12 := propagate (9,13,false) h873 u11 (by decide)
  exact conflict h818 u12 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d902 (e : ℕ → ℕ)
    (h225 : Sat e c225)
    (h235 : Sat e c235)
    (h236 : Sat e c236)
    (h237 : Sat e c237)
    (h238 : Sat e c238)
    (h239 : Sat e c239)
    (h241 : Sat e c241)
    (h242 : Sat e c242)
    (h243 : Sat e c243)
    (h787 : Sat e c787)
    : Sat e c902 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,0,false) h225 u0 (by decide)
  have u2 := propagate (4,2,false) h235 u1 (by decide)
  have u3 := propagate (4,3,false) h236 u2 (by decide)
  have u4 := propagate (4,7,false) h237 u3 (by decide)
  have u5 := propagate (4,8,false) h238 u4 (by decide)
  have u6 := propagate (4,9,false) h239 u5 (by decide)
  have u7 := propagate (4,11,false) h241 u6 (by decide)
  have u8 := propagate (4,12,false) h242 u7 (by decide)
  have u9 := propagate (4,13,false) h243 u8 (by decide)
  exact conflict h787 u9 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d903 (e : ℕ → ℕ)
    (h255 : Sat e c255)
    (h261 : Sat e c261)
    (h274 : Sat e c274)
    (h276 : Sat e c276)
    (h787 : Sat e c787)
    (h813 : Sat e c813)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h882 : Sat e c882)
    (h884 : Sat e c884)
    (h885 : Sat e c885)
    (h889 : Sat e c889)
    (h890 : Sat e c890)
    : Sat e c903 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (6,1,false) h890 u0 (by decide)
  have u2 := propagate (6,3,false) h882 u1 (by decide)
  have u3 := propagate (6,4,false) h884 u2 (by decide)
  have u4 := propagate (6,13,false) h889 u3 (by decide)
  have u5 := propagate (9,4,false) h857 u4 (by decide)
  have u6 := propagate (9,11,false) h885 u5 (by decide)
  have u7 := propagate (9,13,false) h873 u6 (by decide)
  have u8 := propagate (4,10,true) h813 u7 (by decide)
  have u9 := propagate (4,3,false) h255 u8 (by decide)
  have u10 := propagate (4,7,false) h261 u9 (by decide)
  have u11 := propagate (4,11,false) h274 u10 (by decide)
  have u12 := propagate (4,13,false) h276 u11 (by decide)
  exact conflict h787 u12 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d904 (e : ℕ → ℕ)
    (h693 : Sat e c693)
    (h700 : Sat e c700)
    (h712 : Sat e c712)
    (h796 : Sat e c796)
    : Sat e c904 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (12,3,false) h693 u0 (by decide)
  have u2 := propagate (12,4,false) h700 u1 (by decide)
  have u3 := propagate (12,13,false) h712 u2 (by decide)
  exact conflict h796 u3 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d905 (e : ℕ → ℕ)
    (h528 : Sat e c528)
    (h541 : Sat e c541)
    (h554 : Sat e c554)
    (h555 : Sat e c555)
    (h556 : Sat e c556)
    (h697 : Sat e c697)
    (h726 : Sat e c726)
    (h796 : Sat e c796)
    (h817 : Sat e c817)
    (h868 : Sat e c868)
    (h904 : Sat e c904)
    : Sat e c905 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h528 u0 (by decide)
  have u2 := propagate (9,6,false) h541 u1 (by decide)
  have u3 := propagate (9,11,false) h554 u2 (by decide)
  have u4 := propagate (9,12,false) h555 u3 (by decide)
  have u5 := propagate (9,13,false) h556 u4 (by decide)
  have u6 := propagate (12,5,false) h904 u5 (by decide)
  have u7 := propagate (12,10,true) h817 u6 (by decide)
  have u8 := propagate (12,3,false) h697 u7 (by decide)
  have u9 := propagate (12,4,false) h868 u8 (by decide)
  have u10 := propagate (12,13,false) h726 u9 (by decide)
  exact conflict h796 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d906 (e : ℕ → ℕ)
    (h468 : Sat e c468)
    (h476 : Sat e c476)
    (h478 : Sat e c478)
    (h480 : Sat e c480)
    (h481 : Sat e c481)
    (h810 : Sat e c810)
    : Sat e c906 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (8,4,false) h468 u0 (by decide)
  have u2 := propagate (8,6,false) h476 u1 (by decide)
  have u3 := propagate (8,9,false) h478 u2 (by decide)
  have u4 := propagate (8,11,false) h480 u3 (by decide)
  have u5 := propagate (8,12,false) h481 u4 (by decide)
  exact conflict h810 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d909 (e : ℕ → ℕ)
    (h115 : Sat e c115)
    (h132 : Sat e c132)
    (h140 : Sat e c140)
    (h795 : Sat e c795)
    : Sat e c909 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,0,false) h115 u0 (by decide)
  have u2 := propagate (2,4,false) h132 u1 (by decide)
  have u3 := propagate (2,6,false) h140 u2 (by decide)
  exact conflict h795 u3 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d911 (e : ℕ → ℕ)
    (h129 : Sat e c129)
    (h144 : Sat e c144)
    (h155 : Sat e c155)
    (h162 : Sat e c162)
    (h166 : Sat e c166)
    (h811 : Sat e c811)
    : Sat e c911 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,3,false) h129 u0 (by decide)
  have u2 := propagate (2,5,false) h144 u1 (by decide)
  have u3 := propagate (2,7,false) h155 u2 (by decide)
  have u4 := propagate (2,10,false) h162 u3 (by decide)
  have u5 := propagate (2,13,false) h166 u4 (by decide)
  exact conflict h811 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d912 (e : ℕ → ℕ)
    (h123 : Sat e c123)
    (h132 : Sat e c132)
    (h134 : Sat e c134)
    (h136 : Sat e c136)
    (h139 : Sat e c139)
    (h811 : Sat e c811)
    : Sat e c912 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,3,false) h123 u0 (by decide)
  have u2 := propagate (2,5,false) h132 u1 (by decide)
  have u3 := propagate (2,7,false) h134 u2 (by decide)
  have u4 := propagate (2,10,false) h136 u3 (by decide)
  have u5 := propagate (2,13,false) h139 u4 (by decide)
  exact conflict h811 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d914 (e : ℕ → ℕ)
    (h396 : Sat e c396)
    (h413 : Sat e c413)
    (h420 : Sat e c420)
    (h427 : Sat e c427)
    (h431 : Sat e c431)
    (h432 : Sat e c432)
    (h818 : Sat e c818)
    (h824 : Sat e c824)
    (h829 : Sat e c829)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    : Sat e c914 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (7,1,false) h396 u0 (by decide)
  have u2 := propagate (7,3,false) h413 u1 (by decide)
  have u3 := propagate (7,4,false) h420 u2 (by decide)
  have u4 := propagate (7,6,false) h427 u3 (by decide)
  have u5 := propagate (7,11,false) h431 u4 (by decide)
  have u6 := propagate (7,12,false) h432 u5 (by decide)
  have u7 := propagate (9,0,false) h829 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,6,false) h824 u8 (by decide)
  have u10 := propagate (9,11,false) h885 u9 (by decide)
  have u11 := propagate (9,12,false) h875 u10 (by decide)
  have u12 := propagate (9,13,false) h873 u11 (by decide)
  exact conflict h818 u12 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d915 (e : ℕ → ℕ)
    (h299 : Sat e c299)
    (h335 : Sat e c335)
    (h793 : Sat e c793)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h875 : Sat e c875)
    (h879 : Sat e c879)
    (h885 : Sat e c885)
    (h892 : Sat e c892)
    (h893 : Sat e c893)
    (h895 : Sat e c895)
    (h897 : Sat e c897)
    (h899 : Sat e c899)
    (h914 : Sat e c914)
    : Sat e c915 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (5,13,true) h893 u0 (by decide)
  have u2 := propagate (5,1,false) h299 u1 (by decide)
  have u3 := propagate (5,4,false) h892 u2 (by decide)
  have u4 := propagate (5,11,false) h879 u3 (by decide)
  have u5 := propagate (5,12,false) h335 u4 (by decide)
  have u6 := propagate (7,2,false) h895 u5 (by decide)
  have u7 := propagate (7,5,false) h914 u6 (by decide)
  have u8 := propagate (7,8,false) h899 u7 (by decide)
  have u9 := propagate (7,10,false) h897 u8 (by decide)
  have u10 := propagate (9,4,false) h857 u9 (by decide)
  have u11 := propagate (9,6,false) h824 u10 (by decide)
  have u12 := propagate (9,11,false) h885 u11 (by decide)
  have u13 := propagate (9,12,false) h875 u12 (by decide)
  exact conflict h793 u13 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d916 (e : ℕ → ℕ)
    (h752 : Sat e c752)
    (h765 : Sat e c765)
    (h779 : Sat e c779)
    (h780 : Sat e c780)
    (h860 : Sat e c860)
    : Sat e c916 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,4,false) h752 u0 (by decide)
  have u2 := propagate (13,6,false) h765 u1 (by decide)
  have u3 := propagate (13,11,false) h779 u2 (by decide)
  have u4 := propagate (13,12,false) h780 u3 (by decide)
  exact conflict h860 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d918 (e : ℕ → ℕ)
    (h739 : Sat e c739)
    (h741 : Sat e c741)
    (h746 : Sat e c746)
    (h747 : Sat e c747)
    (h860 : Sat e c860)
    : Sat e c918 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,4,false) h739 u0 (by decide)
  have u2 := propagate (13,6,false) h741 u1 (by decide)
  have u3 := propagate (13,11,false) h746 u2 (by decide)
  have u4 := propagate (13,12,false) h747 u3 (by decide)
  exact conflict h860 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d919 (e : ℕ → ℕ)
    (h751 : Sat e c751)
    (h764 : Sat e c764)
    (h776 : Sat e c776)
    (h777 : Sat e c777)
    (h792 : Sat e c792)
    (h824 : Sat e c824)
    (h828 : Sat e c828)
    (h829 : Sat e c829)
    (h857 : Sat e c857)
    (h863 : Sat e c863)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h911 : Sat e c911)
    (h912 : Sat e c912)
    (h916 : Sat e c916)
    (h918 : Sat e c918)
    : Sat e c919 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,0,false) h829 u0 (by decide)
  have u2 := propagate (9,4,false) h857 u1 (by decide)
  have u3 := propagate (9,6,false) h824 u2 (by decide)
  have u4 := propagate (9,11,false) h885 u3 (by decide)
  have u5 := propagate (9,12,false) h875 u4 (by decide)
  have u6 := propagate (13,1,false) h828 u5 (by decide)
  have u7 := propagate (2,4,false) h912 u6 (by decide)
  have u8 := propagate (2,11,false) h911 u7 (by decide)
  have u9 := propagate (13,2,false) h918 u8 (by decide)
  have u10 := propagate (13,9,false) h916 u9 (by decide)
  have u11 := propagate (13,8,true) h863 u10 (by decide)
  have u12 := propagate (13,4,false) h751 u11 (by decide)
  have u13 := propagate (13,6,false) h764 u12 (by decide)
  have u14 := propagate (13,11,false) h776 u13 (by decide)
  have u15 := propagate (13,12,false) h777 u14 (by decide)
  exact conflict h792 u15 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d920 (e : ℕ → ℕ)
    (h507 : Sat e c507)
    (h524 : Sat e c524)
    (h532 : Sat e c532)
    (h536 : Sat e c536)
    (h537 : Sat e c537)
    (h734 : Sat e c734)
    (h751 : Sat e c751)
    (h764 : Sat e c764)
    (h776 : Sat e c776)
    (h777 : Sat e c777)
    (h792 : Sat e c792)
    : Sat e c920 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,0,false) h507 u0 (by decide)
  have u2 := propagate (9,4,false) h524 u1 (by decide)
  have u3 := propagate (9,6,false) h532 u2 (by decide)
  have u4 := propagate (9,11,false) h536 u3 (by decide)
  have u5 := propagate (9,12,false) h537 u4 (by decide)
  have u6 := propagate (13,1,false) h734 u5 (by decide)
  have u7 := propagate (13,4,false) h751 u6 (by decide)
  have u8 := propagate (13,6,false) h764 u7 (by decide)
  have u9 := propagate (13,11,false) h776 u8 (by decide)
  have u10 := propagate (13,12,false) h777 u9 (by decide)
  exact conflict h792 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d921 (e : ℕ → ℕ)
    (h741 : Sat e c741)
    (h764 : Sat e c764)
    (h765 : Sat e c765)
    (h863 : Sat e c863)
    (h911 : Sat e c911)
    (h912 : Sat e c912)
    : Sat e c921 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,4,false) h912 u0 (by decide)
  have u2 := propagate (2,11,false) h911 u1 (by decide)
  have u3 := propagate (13,2,false) h741 u2 (by decide)
  have u4 := propagate (13,8,false) h764 u3 (by decide)
  have u5 := propagate (13,9,false) h765 u4 (by decide)
  exact conflict h863 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d922 (e : ℕ → ℕ)
    (h752 : Sat e c752)
    (h779 : Sat e c779)
    (h780 : Sat e c780)
    (h856 : Sat e c856)
    (h860 : Sat e c860)
    : Sat e c922 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,4,false) h752 u0 (by decide)
  have u2 := propagate (13,11,false) h779 u1 (by decide)
  have u3 := propagate (13,12,false) h780 u2 (by decide)
  have u4 := propagate (9,5,false) h856 u3 (by decide)
  exact conflict h860 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d923 (e : ℕ → ℕ)
    (h191 : Sat e c191)
    (h739 : Sat e c739)
    (h746 : Sat e c746)
    (h747 : Sat e c747)
    (h792 : Sat e c792)
    (h795 : Sat e c795)
    (h822 : Sat e c822)
    (h824 : Sat e c824)
    (h828 : Sat e c828)
    (h829 : Sat e c829)
    (h851 : Sat e c851)
    (h852 : Sat e c852)
    (h855 : Sat e c855)
    (h857 : Sat e c857)
    (h861 : Sat e c861)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h911 : Sat e c911)
    (h912 : Sat e c912)
    (h919 : Sat e c919)
    (h920 : Sat e c920)
    (h921 : Sat e c921)
    (h922 : Sat e c922)
    : Sat e c923 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,0,false) h829 u0 (by decide)
  have u2 := propagate (9,4,false) h857 u1 (by decide)
  have u3 := propagate (9,6,false) h824 u2 (by decide)
  have u4 := propagate (9,11,false) h885 u3 (by decide)
  have u5 := propagate (9,12,false) h875 u4 (by decide)
  have u6 := propagate (13,1,false) h828 u5 (by decide)
  have u7 := propagate (2,4,false) h912 u6 (by decide)
  have u8 := propagate (2,6,false) h851 u7 (by decide)
  have u9 := propagate (2,11,false) h911 u8 (by decide)
  have u10 := propagate (3,9,true) h795 u9 (by decide)
  have u11 := propagate (3,5,false) h191 u10 (by decide)
  have u12 := propagate (3,7,false) h861 u11 (by decide)
  have u13 := propagate (3,10,false) h855 u12 (by decide)
  have u14 := propagate (3,13,false) h852 u13 (by decide)
  have u15 := propagate (9,5,true) h919 u14 (by decide)
  have u16 := propagate (13,8,false) h920 u15 (by decide)
  have u17 := propagate (13,6,false) h921 u16 (by decide)
  have u18 := propagate (13,9,false) h922 u17 (by decide)
  have u19 := propagate (13,2,true) h822 u18 (by decide)
  have u20 := propagate (13,4,false) h739 u19 (by decide)
  have u21 := propagate (13,11,false) h746 u20 (by decide)
  have u22 := propagate (13,12,false) h747 u21 (by decide)
  exact conflict h792 u22 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d924 (e : ℕ → ℕ)
    (h234 : Sat e c234)
    (h251 : Sat e c251)
    (h269 : Sat e c269)
    (h273 : Sat e c273)
    (h279 : Sat e c279)
    (h903 : Sat e c903)
    : Sat e c924 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,0,false) h234 u0 (by decide)
  have u2 := propagate (4,2,false) h251 u1 (by decide)
  have u3 := propagate (4,8,false) h269 u2 (by decide)
  have u4 := propagate (4,9,false) h273 u3 (by decide)
  have u5 := propagate (4,12,false) h279 u4 (by decide)
  exact conflict h903 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d925 (e : ℕ → ℕ)
    (h228 : Sat e c228)
    (h245 : Sat e c245)
    (h260 : Sat e c260)
    (h813 : Sat e c813)
    (h821 : Sat e c821)
    (h857 : Sat e c857)
    (h864 : Sat e c864)
    (h873 : Sat e c873)
    (h882 : Sat e c882)
    (h884 : Sat e c884)
    (h885 : Sat e c885)
    (h889 : Sat e c889)
    (h890 : Sat e c890)
    (h924 : Sat e c924)
    : Sat e c925 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,13,false) h924 u0 (by decide)
  have u2 := propagate (4,7,true) h821 u1 (by decide)
  have u3 := propagate (4,0,false) h228 u2 (by decide)
  have u4 := propagate (4,2,false) h245 u3 (by decide)
  have u5 := propagate (4,8,false) h864 u4 (by decide)
  have u6 := propagate (4,9,false) h260 u5 (by decide)
  have u7 := propagate (6,1,false) h890 u6 (by decide)
  have u8 := propagate (6,3,false) h882 u7 (by decide)
  have u9 := propagate (6,4,false) h884 u8 (by decide)
  have u10 := propagate (6,13,false) h889 u9 (by decide)
  have u11 := propagate (9,4,false) h857 u10 (by decide)
  have u12 := propagate (9,11,false) h885 u11 (by decide)
  have u13 := propagate (9,13,false) h873 u12 (by decide)
  exact conflict h813 u13 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d927 (e : ℕ → ℕ)
    (h351 : Sat e c351)
    (h377 : Sat e c377)
    (h383 : Sat e c383)
    (h385 : Sat e c385)
    (h814 : Sat e c814)
    : Sat e c927 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (6,1,false) h351 u0 (by decide)
  have u2 := propagate (6,5,false) h377 u1 (by decide)
  have u3 := propagate (6,10,false) h383 u2 (by decide)
  have u4 := propagate (6,13,false) h385 u3 (by decide)
  exact conflict h814 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d928 (e : ℕ → ℕ)
    (h344 : Sat e c344)
    (h361 : Sat e c361)
    (h368 : Sat e c368)
    (h374 : Sat e c374)
    (h383 : Sat e c383)
    (h386 : Sat e c386)
    (h389 : Sat e c389)
    (h390 : Sat e c390)
    (h788 : Sat e c788)
    : Sat e c928 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (6,0,false) h344 u0 (by decide)
  have u2 := propagate (6,2,false) h361 u1 (by decide)
  have u3 := propagate (6,3,false) h368 u2 (by decide)
  have u4 := propagate (6,4,false) h374 u3 (by decide)
  have u5 := propagate (6,8,false) h383 u4 (by decide)
  have u6 := propagate (6,9,false) h386 u5 (by decide)
  have u7 := propagate (6,12,false) h389 u6 (by decide)
  have u8 := propagate (6,13,false) h390 u7 (by decide)
  exact conflict h788 u8 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d929 (e : ℕ → ℕ)
    (h341 : Sat e c341)
    (h358 : Sat e c358)
    (h378 : Sat e c378)
    (h380 : Sat e c380)
    (h788 : Sat e c788)
    (h814 : Sat e c814)
    (h882 : Sat e c882)
    (h884 : Sat e c884)
    (h889 : Sat e c889)
    (h890 : Sat e c890)
    (h927 : Sat e c927)
    (h928 : Sat e c928)
    : Sat e c929 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (6,1,false) h890 u0 (by decide)
  have u2 := propagate (6,10,false) h928 u1 (by decide)
  have u3 := propagate (6,13,false) h889 u2 (by decide)
  have u4 := propagate (6,5,true) h814 u3 (by decide)
  have u5 := propagate (6,0,false) h341 u4 (by decide)
  have u6 := propagate (6,2,false) h358 u5 (by decide)
  have u7 := propagate (6,3,false) h882 u6 (by decide)
  have u8 := propagate (6,4,false) h884 u7 (by decide)
  have u9 := propagate (6,8,false) h927 u8 (by decide)
  have u10 := propagate (6,9,false) h378 u9 (by decide)
  have u11 := propagate (6,12,false) h380 u10 (by decide)
  exact conflict h788 u11 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d930 (e : ℕ → ℕ)
    (h206 : Sat e c206)
    (h792 : Sat e c792)
    (h824 : Sat e c824)
    (h828 : Sat e c828)
    (h829 : Sat e c829)
    (h857 : Sat e c857)
    (h858 : Sat e c858)
    (h861 : Sat e c861)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h911 : Sat e c911)
    (h912 : Sat e c912)
    : Sat e c930 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,4,false) h912 u0 (by decide)
  have u2 := propagate (2,11,false) h911 u1 (by decide)
  have u3 := propagate (9,0,false) h829 u2 (by decide)
  have u4 := propagate (9,4,false) h857 u3 (by decide)
  have u5 := propagate (9,6,false) h824 u4 (by decide)
  have u6 := propagate (9,11,false) h885 u5 (by decide)
  have u7 := propagate (9,12,false) h875 u6 (by decide)
  have u8 := propagate (13,1,false) h828 u7 (by decide)
  have u9 := propagate (13,4,true) h792 u8 (by decide)
  have u10 := propagate (3,7,true) h858 u9 (by decide)
  have u11 := propagate (3,11,true) h861 u10 (by decide)
  exact conflict h206 u11 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d931 (e : ℕ → ℕ)
    (h170 : Sat e c170)
    (h171 : Sat e c171)
    (h172 : Sat e c172)
    (h175 : Sat e c175)
    (h176 : Sat e c176)
    (h177 : Sat e c177)
    (h178 : Sat e c178)
    (h822 : Sat e c822)
    : Sat e c931 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,5,false) h170 u0 (by decide)
  have u2 := propagate (3,6,false) h171 u1 (by decide)
  have u3 := propagate (3,7,false) h172 u2 (by decide)
  have u4 := propagate (3,10,false) h175 u3 (by decide)
  have u5 := propagate (3,11,false) h176 u4 (by decide)
  have u6 := propagate (3,12,false) h177 u5 (by decide)
  have u7 := propagate (3,13,false) h178 u6 (by decide)
  exact conflict h822 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d932 (e : ℕ → ℕ)
    (h1 : Sat e c1)
    (h11 : Sat e c11)
    (h13 : Sat e c13)
    (h17 : Sat e c17)
    (h18 : Sat e c18)
    (h19 : Sat e c19)
    (h820 : Sat e c820)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    : Sat e c932 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,1,false) h1 u0 (by decide)
  have u2 := propagate (0,4,false) h11 u1 (by decide)
  have u3 := propagate (0,6,false) h13 u2 (by decide)
  have u4 := propagate (0,11,false) h17 u3 (by decide)
  have u5 := propagate (0,12,false) h18 u4 (by decide)
  have u6 := propagate (0,13,false) h19 u5 (by decide)
  have u7 := propagate (9,4,false) h857 u6 (by decide)
  have u8 := propagate (9,6,false) h824 u7 (by decide)
  have u9 := propagate (9,11,false) h885 u8 (by decide)
  have u10 := propagate (9,12,false) h875 u9 (by decide)
  have u11 := propagate (9,13,false) h873 u10 (by decide)
  exact conflict h820 u11 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d933 (e : ℕ → ℕ)
    (h6 : Sat e c6)
    (h36 : Sat e c36)
    (h48 : Sat e c48)
    (h49 : Sat e c49)
    (h820 : Sat e c820)
    (h824 : Sat e c824)
    (h846 : Sat e c846)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h932 : Sat e c932)
    : Sat e c933 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,2,false) h932 u0 (by decide)
  have u2 := propagate (0,9,true) h846 u1 (by decide)
  have u3 := propagate (0,1,false) h6 u2 (by decide)
  have u4 := propagate (0,6,false) h36 u3 (by decide)
  have u5 := propagate (0,12,false) h48 u4 (by decide)
  have u6 := propagate (0,13,false) h49 u5 (by decide)
  have u7 := propagate (9,4,false) h857 u6 (by decide)
  have u8 := propagate (9,6,false) h824 u7 (by decide)
  have u9 := propagate (9,11,false) h885 u8 (by decide)
  have u10 := propagate (9,12,false) h875 u9 (by decide)
  have u11 := propagate (9,13,false) h873 u10 (by decide)
  exact conflict h820 u11 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d934 (e : ℕ → ℕ)
    (h11 : Sat e c11)
    (h20 : Sat e c20)
    (h22 : Sat e c22)
    (h23 : Sat e c23)
    (h24 : Sat e c24)
    (h27 : Sat e c27)
    (h791 : Sat e c791)
    : Sat e c934 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,2,false) h11 u0 (by decide)
  have u2 := propagate (0,5,false) h20 u1 (by decide)
  have u3 := propagate (0,7,false) h22 u2 (by decide)
  have u4 := propagate (0,9,false) h23 u3 (by decide)
  have u5 := propagate (0,10,false) h24 u4 (by decide)
  have u6 := propagate (0,13,false) h27 u5 (by decide)
  exact conflict h791 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d935 (e : ℕ → ℕ)
    (h33 : Sat e c33)
    (h51 : Sat e c51)
    (h791 : Sat e c791)
    : Sat e c935 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,5,false) h33 u0 (by decide)
  have u2 := propagate (0,10,false) h51 u1 (by decide)
  exact conflict h791 u2 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d936 (e : ℕ → ℕ)
    (h28 : Sat e c28)
    (h37 : Sat e c37)
    (h791 : Sat e c791)
    (h806 : Sat e c806)
    (h845 : Sat e c845)
    (h934 : Sat e c934)
    (h935 : Sat e c935)
    : Sat e c936 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,4,false) h934 u0 (by decide)
  have u2 := propagate (0,7,false) h845 u1 (by decide)
  have u3 := propagate (0,12,false) h935 u2 (by decide)
  have u4 := propagate (0,6,true) h806 u3 (by decide)
  have u5 := propagate (0,5,false) h28 u4 (by decide)
  have u6 := propagate (0,10,false) h37 u5 (by decide)
  exact conflict h791 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d937 (e : ℕ → ℕ)
    (h32 : Sat e c32)
    (h43 : Sat e c43)
    (h50 : Sat e c50)
    (h791 : Sat e c791)
    : Sat e c937 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,5,false) h32 u0 (by decide)
  have u2 := propagate (0,7,false) h43 u1 (by decide)
  have u3 := propagate (0,10,false) h50 u2 (by decide)
  exact conflict h791 u3 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d938 (e : ℕ → ℕ)
    (h691 : Sat e c691)
    (h712 : Sat e c712)
    (h721 : Sat e c721)
    (h724 : Sat e c724)
    (h726 : Sat e c726)
    (h817 : Sat e c817)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    : Sat e c938 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,6,false) h824 u1 (by decide)
  have u3 := propagate (9,11,false) h885 u2 (by decide)
  have u4 := propagate (9,12,false) h875 u3 (by decide)
  have u5 := propagate (9,13,false) h873 u4 (by decide)
  have u6 := propagate (12,2,false) h691 u5 (by decide)
  have u7 := propagate (12,5,false) h712 u6 (by decide)
  have u8 := propagate (12,8,false) h721 u7 (by decide)
  have u9 := propagate (12,9,false) h724 u8 (by decide)
  have u10 := propagate (12,10,false) h726 u9 (by decide)
  exact conflict h817 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d939 (e : ℕ → ℕ)
    (h673 : Sat e c673)
    (h678 : Sat e c678)
    (h679 : Sat e c679)
    (h817 : Sat e c817)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h936 : Sat e c936)
    (h937 : Sat e c937)
    (h938 : Sat e c938)
    : Sat e c939 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,6,false) h824 u1 (by decide)
  have u3 := propagate (9,11,false) h885 u2 (by decide)
  have u4 := propagate (9,12,false) h875 u3 (by decide)
  have u5 := propagate (9,13,false) h873 u4 (by decide)
  have u6 := propagate (0,11,false) h937 u5 (by decide)
  have u7 := propagate (12,13,false) h938 u6 (by decide)
  have u8 := propagate (12,1,true) h936 u7 (by decide)
  have u9 := propagate (12,2,false) h673 u8 (by decide)
  have u10 := propagate (12,8,false) h678 u9 (by decide)
  have u11 := propagate (12,9,false) h679 u10 (by decide)
  exact conflict h817 u11 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d940 (e : ℕ → ℕ)
    (h526 : Sat e c526)
    (h533 : Sat e c533)
    (h539 : Sat e c539)
    (h546 : Sat e c546)
    (h547 : Sat e c547)
    (h548 : Sat e c548)
    (h685 : Sat e c685)
    (h708 : Sat e c708)
    (h709 : Sat e c709)
    (h712 : Sat e c712)
    (h798 : Sat e c798)
    : Sat e c940 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h526 u0 (by decide)
  have u2 := propagate (9,5,false) h533 u1 (by decide)
  have u3 := propagate (9,6,false) h539 u2 (by decide)
  have u4 := propagate (9,10,false) h546 u3 (by decide)
  have u5 := propagate (9,11,false) h547 u4 (by decide)
  have u6 := propagate (9,12,false) h548 u5 (by decide)
  have u7 := propagate (12,2,false) h685 u6 (by decide)
  have u8 := propagate (12,8,false) h708 u7 (by decide)
  have u9 := propagate (12,9,false) h709 u8 (by decide)
  have u10 := propagate (12,13,false) h712 u9 (by decide)
  exact conflict h798 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d941 (e : ℕ → ℕ)
    (h232 : Sat e c232)
    (h249 : Sat e c249)
    (h267 : Sat e c267)
    (h271 : Sat e c271)
    (h685 : Sat e c685)
    (h693 : Sat e c693)
    (h700 : Sat e c700)
    (h708 : Sat e c708)
    (h709 : Sat e c709)
    (h712 : Sat e c712)
    (h796 : Sat e c796)
    (h813 : Sat e c813)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h882 : Sat e c882)
    (h884 : Sat e c884)
    (h885 : Sat e c885)
    (h889 : Sat e c889)
    (h890 : Sat e c890)
    (h940 : Sat e c940)
    : Sat e c941 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (12,2,false) h685 u0 (by decide)
  have u2 := propagate (12,3,false) h693 u1 (by decide)
  have u3 := propagate (12,4,false) h700 u2 (by decide)
  have u4 := propagate (12,8,false) h708 u3 (by decide)
  have u5 := propagate (12,9,false) h709 u4 (by decide)
  have u6 := propagate (12,13,false) h712 u5 (by decide)
  have u7 := propagate (4,11,true) h796 u6 (by decide)
  have u8 := propagate (4,0,false) h232 u7 (by decide)
  have u9 := propagate (4,2,false) h249 u8 (by decide)
  have u10 := propagate (4,8,false) h267 u9 (by decide)
  have u11 := propagate (4,9,false) h271 u10 (by decide)
  have u12 := propagate (6,1,false) h890 u11 (by decide)
  have u13 := propagate (6,3,false) h882 u12 (by decide)
  have u14 := propagate (6,4,false) h884 u13 (by decide)
  have u15 := propagate (6,13,false) h889 u14 (by decide)
  have u16 := propagate (9,4,false) h857 u15 (by decide)
  have u17 := propagate (9,7,false) h940 u16 (by decide)
  have u18 := propagate (9,11,false) h885 u17 (by decide)
  have u19 := propagate (9,13,false) h873 u18 (by decide)
  exact conflict h813 u19 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d942 (e : ℕ → ℕ)
    (h630 : Sat e c630)
    (h645 : Sat e c645)
    (h651 : Sat e c651)
    (h661 : Sat e c661)
    (h815 : Sat e c815)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    : Sat e c942 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,12,false) h875 u1 (by decide)
  have u3 := propagate (9,13,false) h873 u2 (by decide)
  have u4 := propagate (11,1,false) h630 u3 (by decide)
  have u5 := propagate (11,3,false) h645 u4 (by decide)
  have u6 := propagate (11,4,false) h651 u5 (by decide)
  have u7 := propagate (11,13,false) h661 u6 (by decide)
  exact conflict h815 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d943 (e : ℕ → ℕ)
    (h620 : Sat e c620)
    (h637 : Sat e c637)
    (h651 : Sat e c651)
    (h653 : Sat e c653)
    (h654 : Sat e c654)
    (h655 : Sat e c655)
    (h812 : Sat e c812)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h885 : Sat e c885)
    : Sat e c943 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,6,false) h824 u1 (by decide)
  have u3 := propagate (9,11,false) h885 u2 (by decide)
  have u4 := propagate (9,13,false) h873 u3 (by decide)
  have u5 := propagate (11,0,false) h620 u4 (by decide)
  have u6 := propagate (11,2,false) h637 u5 (by decide)
  have u7 := propagate (11,5,false) h651 u6 (by decide)
  have u8 := propagate (11,8,false) h653 u7 (by decide)
  have u9 := propagate (11,9,false) h654 u8 (by decide)
  have u10 := propagate (11,10,false) h655 u9 (by decide)
  exact conflict h812 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d944 (e : ℕ → ℕ)
    (h617 : Sat e c617)
    (h619 : Sat e c619)
    (h620 : Sat e c620)
    (h626 : Sat e c626)
    (h815 : Sat e c815)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    : Sat e c944 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,12,false) h875 u1 (by decide)
  have u3 := propagate (9,13,false) h873 u2 (by decide)
  have u4 := propagate (11,1,false) h617 u3 (by decide)
  have u5 := propagate (11,3,false) h619 u4 (by decide)
  have u6 := propagate (11,4,false) h620 u5 (by decide)
  have u7 := propagate (11,13,false) h626 u6 (by decide)
  exact conflict h815 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d945 (e : ℕ → ℕ)
    (h619 : Sat e c619)
    (h636 : Sat e c636)
    (h645 : Sat e c645)
    (h647 : Sat e c647)
    (h648 : Sat e c648)
    (h649 : Sat e c649)
    (h812 : Sat e c812)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h885 : Sat e c885)
    : Sat e c945 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,6,false) h824 u1 (by decide)
  have u3 := propagate (9,11,false) h885 u2 (by decide)
  have u4 := propagate (9,13,false) h873 u3 (by decide)
  have u5 := propagate (11,0,false) h619 u4 (by decide)
  have u6 := propagate (11,2,false) h636 u5 (by decide)
  have u7 := propagate (11,5,false) h645 u6 (by decide)
  have u8 := propagate (11,8,false) h647 u7 (by decide)
  have u9 := propagate (11,9,false) h648 u8 (by decide)
  have u10 := propagate (11,10,false) h649 u9 (by decide)
  exact conflict h812 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d946 (e : ℕ → ℕ)
    (h627 : Sat e c627)
    (h636 : Sat e c636)
    (h637 : Sat e c637)
    (h643 : Sat e c643)
    (h815 : Sat e c815)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    : Sat e c946 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,12,false) h875 u1 (by decide)
  have u3 := propagate (9,13,false) h873 u2 (by decide)
  have u4 := propagate (11,1,false) h627 u3 (by decide)
  have u5 := propagate (11,3,false) h636 u4 (by decide)
  have u6 := propagate (11,4,false) h637 u5 (by decide)
  have u7 := propagate (11,13,false) h643 u6 (by decide)
  exact conflict h815 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d947 (e : ℕ → ℕ)
    (h617 : Sat e c617)
    (h627 : Sat e c627)
    (h630 : Sat e c630)
    (h632 : Sat e c632)
    (h633 : Sat e c633)
    (h634 : Sat e c634)
    (h812 : Sat e c812)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h885 : Sat e c885)
    : Sat e c947 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,6,false) h824 u1 (by decide)
  have u3 := propagate (9,11,false) h885 u2 (by decide)
  have u4 := propagate (9,13,false) h873 u3 (by decide)
  have u5 := propagate (11,0,false) h617 u4 (by decide)
  have u6 := propagate (11,2,false) h627 u5 (by decide)
  have u7 := propagate (11,5,false) h630 u6 (by decide)
  have u8 := propagate (11,8,false) h632 u7 (by decide)
  have u9 := propagate (11,9,false) h633 u8 (by decide)
  have u10 := propagate (11,10,false) h634 u9 (by decide)
  exact conflict h812 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d948 (e : ℕ → ℕ)
    (h697 : Sat e c697)
    (h817 : Sat e c817)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h868 : Sat e c868)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h878 : Sat e c878)
    (h885 : Sat e c885)
    (h904 : Sat e c904)
    (h905 : Sat e c905)
    (h938 : Sat e c938)
    : Sat e c948 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,10,false) h905 u0 (by decide)
  have u2 := propagate (9,11,false) h885 u1 (by decide)
  have u3 := propagate (9,12,false) h875 u2 (by decide)
  have u4 := propagate (9,13,false) h873 u3 (by decide)
  have u5 := propagate (12,4,false) h868 u4 (by decide)
  have u6 := propagate (12,13,false) h938 u5 (by decide)
  have u7 := propagate (12,3,true) h878 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,6,false) h824 u8 (by decide)
  have u10 := propagate (12,5,false) h904 u9 (by decide)
  have u11 := propagate (12,10,true) h817 u10 (by decide)
  exact conflict h697 u11 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d949 (e : ℕ → ℕ)
    (h749 : Sat e c749)
    (h754 : Sat e c754)
    (h755 : Sat e c755)
    (h808 : Sat e c808)
    (h925 : Sat e c925)
    : Sat e c949 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,4,true) h925 u0 (by decide)
  have u2 := propagate (13,6,false) h749 u1 (by decide)
  have u3 := propagate (13,11,false) h754 u2 (by decide)
  have u4 := propagate (13,12,false) h755 u3 (by decide)
  exact conflict h808 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d950 (e : ℕ → ℕ)
    (h751 : Sat e c751)
    (h764 : Sat e c764)
    (h776 : Sat e c776)
    (h777 : Sat e c777)
    (h856 : Sat e c856)
    (h860 : Sat e c860)
    : Sat e c950 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,4,false) h751 u0 (by decide)
  have u2 := propagate (13,6,false) h764 u1 (by decide)
  have u3 := propagate (13,11,false) h776 u2 (by decide)
  have u4 := propagate (13,12,false) h777 u3 (by decide)
  have u5 := propagate (9,5,false) h856 u4 (by decide)
  exact conflict h860 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d951 (e : ℕ → ℕ)
    (h225 : Sat e c225)
    (h235 : Sat e c235)
    (h239 : Sat e c239)
    (h242 : Sat e c242)
    (h746 : Sat e c746)
    (h779 : Sat e c779)
    (h792 : Sat e c792)
    (h813 : Sat e c813)
    (h824 : Sat e c824)
    (h828 : Sat e c828)
    (h829 : Sat e c829)
    (h857 : Sat e c857)
    (h864 : Sat e c864)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h882 : Sat e c882)
    (h884 : Sat e c884)
    (h885 : Sat e c885)
    (h889 : Sat e c889)
    (h890 : Sat e c890)
    (h929 : Sat e c929)
    (h950 : Sat e c950)
    : Sat e c951 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,0,false) h829 u0 (by decide)
  have u2 := propagate (9,4,false) h857 u1 (by decide)
  have u3 := propagate (9,6,false) h824 u2 (by decide)
  have u4 := propagate (9,11,false) h885 u3 (by decide)
  have u5 := propagate (9,12,false) h875 u4 (by decide)
  have u6 := propagate (13,1,false) h828 u5 (by decide)
  have u7 := propagate (13,11,true) h792 u6 (by decide)
  have u8 := propagate (13,2,false) h746 u7 (by decide)
  have u9 := propagate (13,8,false) h950 u8 (by decide)
  have u10 := propagate (13,9,false) h779 u9 (by decide)
  have u11 := propagate (4,1,true) h929 u10 (by decide)
  have u12 := propagate (4,0,false) h225 u11 (by decide)
  have u13 := propagate (4,2,false) h235 u12 (by decide)
  have u14 := propagate (4,8,false) h864 u13 (by decide)
  have u15 := propagate (4,9,false) h239 u14 (by decide)
  have u16 := propagate (4,12,false) h242 u15 (by decide)
  have u17 := propagate (6,1,false) h890 u16 (by decide)
  have u18 := propagate (6,3,false) h882 u17 (by decide)
  have u19 := propagate (6,4,false) h884 u18 (by decide)
  have u20 := propagate (6,13,false) h889 u19 (by decide)
  have u21 := propagate (9,13,false) h873 u20 (by decide)
  exact conflict h813 u21 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d952 (e : ℕ → ℕ)
    (h225 : Sat e c225)
    (h235 : Sat e c235)
    (h238 : Sat e c238)
    (h239 : Sat e c239)
    (h240 : Sat e c240)
    (h242 : Sat e c242)
    (h813 : Sat e c813)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h882 : Sat e c882)
    (h884 : Sat e c884)
    (h885 : Sat e c885)
    (h889 : Sat e c889)
    (h890 : Sat e c890)
    : Sat e c952 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,0,false) h225 u0 (by decide)
  have u2 := propagate (4,2,false) h235 u1 (by decide)
  have u3 := propagate (4,8,false) h238 u2 (by decide)
  have u4 := propagate (4,9,false) h239 u3 (by decide)
  have u5 := propagate (4,10,false) h240 u4 (by decide)
  have u6 := propagate (4,12,false) h242 u5 (by decide)
  have u7 := propagate (6,1,false) h890 u6 (by decide)
  have u8 := propagate (6,3,false) h882 u7 (by decide)
  have u9 := propagate (6,4,false) h884 u8 (by decide)
  have u10 := propagate (6,13,false) h889 u9 (by decide)
  have u11 := propagate (9,4,false) h857 u10 (by decide)
  have u12 := propagate (9,11,false) h885 u11 (by decide)
  have u13 := propagate (9,13,false) h873 u12 (by decide)
  exact conflict h813 u13 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d953 (e : ℕ → ℕ)
    (h534 : Sat e c534)
    (h545 : Sat e c545)
    (h550 : Sat e c550)
    (h553 : Sat e c553)
    (h807 : Sat e c807)
    : Sat e c953 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,5,false) h534 u0 (by decide)
  have u2 := propagate (9,7,false) h545 u1 (by decide)
  have u3 := propagate (9,10,false) h550 u2 (by decide)
  have u4 := propagate (9,13,false) h553 u3 (by decide)
  exact conflict h807 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d954 (e : ℕ → ℕ)
    (h43 : Sat e c43)
    (h47 : Sat e c47)
    (h54 : Sat e c54)
    (h678 : Sat e c678)
    (h695 : Sat e c695)
    (h719 : Sat e c719)
    (h797 : Sat e c797)
    (h932 : Sat e c932)
    (h933 : Sat e c933)
    (h938 : Sat e c938)
    (h941 : Sat e c941)
    (h948 : Sat e c948)
    (h953 : Sat e c953)
    : Sat e c954 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (12,8,true) h948 u0 (by decide)
  have u2 := propagate (12,1,false) h678 u1 (by decide)
  have u3 := propagate (12,3,false) h695 u2 (by decide)
  have u4 := propagate (12,5,false) h941 u3 (by decide)
  have u5 := propagate (12,10,false) h719 u4 (by decide)
  have u6 := propagate (9,8,false) h953 u5 (by decide)
  have u7 := propagate (0,2,false) h932 u6 (by decide)
  have u8 := propagate (12,13,false) h938 u7 (by decide)
  have u9 := propagate (0,11,true) h933 u8 (by decide)
  have u10 := propagate (0,7,false) h43 u9 (by decide)
  have u11 := propagate (0,9,false) h47 u10 (by decide)
  have u12 := propagate (0,13,false) h54 u11 (by decide)
  exact conflict h797 u12 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d955 (e : ℕ → ℕ)
    (h11 : Sat e c11)
    (h20 : Sat e c20)
    (h22 : Sat e c22)
    (h23 : Sat e c23)
    (h24 : Sat e c24)
    (h27 : Sat e c27)
    (h175 : Sat e c175)
    (h199 : Sat e c199)
    (h218 : Sat e c218)
    (h219 : Sat e c219)
    (h791 : Sat e c791)
    : Sat e c955 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,2,false) h11 u0 (by decide)
  have u2 := propagate (0,5,false) h20 u1 (by decide)
  have u3 := propagate (0,7,false) h22 u2 (by decide)
  have u4 := propagate (0,9,false) h23 u3 (by decide)
  have u5 := propagate (0,10,false) h24 u4 (by decide)
  have u6 := propagate (0,13,false) h27 u5 (by decide)
  have u7 := propagate (3,0,false) h175 u6 (by decide)
  have u8 := propagate (3,6,false) h199 u7 (by decide)
  have u9 := propagate (3,11,false) h218 u8 (by decide)
  have u10 := propagate (3,12,false) h219 u9 (by decide)
  exact conflict h791 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d956 (e : ℕ → ℕ)
    (h188 : Sat e c188)
    (h196 : Sat e c196)
    (h202 : Sat e c202)
    (h902 : Sat e c902)
    (h949 : Sat e c949)
    (h950 : Sat e c950)
    : Sat e c956 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,5,false) h188 u0 (by decide)
  have u2 := propagate (3,7,false) h196 u1 (by decide)
  have u3 := propagate (3,13,false) h202 u2 (by decide)
  have u4 := propagate (4,1,false) h902 u3 (by decide)
  have u5 := propagate (13,8,true) h949 u4 (by decide)
  exact conflict h950 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d957 (e : ℕ → ℕ)
    (h11 : Sat e c11)
    (h20 : Sat e c20)
    (h22 : Sat e c22)
    (h23 : Sat e c23)
    (h24 : Sat e c24)
    (h27 : Sat e c27)
    (h178 : Sat e c178)
    (h202 : Sat e c202)
    (h222 : Sat e c222)
    (h223 : Sat e c223)
    (h791 : Sat e c791)
    : Sat e c957 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,2,false) h11 u0 (by decide)
  have u2 := propagate (0,5,false) h20 u1 (by decide)
  have u3 := propagate (0,7,false) h22 u2 (by decide)
  have u4 := propagate (0,9,false) h23 u3 (by decide)
  have u5 := propagate (0,10,false) h24 u4 (by decide)
  have u6 := propagate (0,13,false) h27 u5 (by decide)
  have u7 := propagate (3,0,false) h178 u6 (by decide)
  have u8 := propagate (3,6,false) h202 u7 (by decide)
  have u9 := propagate (3,11,false) h222 u8 (by decide)
  have u10 := propagate (3,12,false) h223 u9 (by decide)
  exact conflict h791 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d958 (e : ℕ → ℕ)
    (h194 : Sat e c194)
    (h207 : Sat e c207)
    (h902 : Sat e c902)
    (h949 : Sat e c949)
    (h950 : Sat e c950)
    : Sat e c958 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,5,false) h194 u0 (by decide)
  have u2 := propagate (3,7,false) h207 u1 (by decide)
  have u3 := propagate (4,1,false) h902 u2 (by decide)
  have u4 := propagate (13,8,true) h949 u3 (by decide)
  exact conflict h950 u4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d959 (e : ℕ → ℕ)
    (h193 : Sat e c193)
    (h206 : Sat e c206)
    (h749 : Sat e c749)
    (h754 : Sat e c754)
    (h755 : Sat e c755)
    (h808 : Sat e c808)
    (h925 : Sat e c925)
    (h931 : Sat e c931)
    (h934 : Sat e c934)
    (h950 : Sat e c950)
    (h952 : Sat e c952)
    (h955 : Sat e c955)
    (h956 : Sat e c956)
    (h957 : Sat e c957)
    (h958 : Sat e c958)
    : Sat e c959 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,8,false) h950 u0 (by decide)
  have u2 := propagate (3,0,false) h931 u1 (by decide)
  have u3 := propagate (3,10,false) h955 u2 (by decide)
  have u4 := propagate (3,6,false) h956 u3 (by decide)
  have u5 := propagate (3,13,false) h957 u4 (by decide)
  have u6 := propagate (3,12,false) h958 u5 (by decide)
  have u7 := propagate (3,11,true) h934 u6 (by decide)
  have u8 := propagate (3,5,false) h193 u7 (by decide)
  have u9 := propagate (3,7,false) h206 u8 (by decide)
  have u10 := propagate (4,1,false) h952 u9 (by decide)
  have u11 := propagate (13,4,true) h925 u10 (by decide)
  have u12 := propagate (13,6,false) h749 u11 (by decide)
  have u13 := propagate (13,11,false) h754 u12 (by decide)
  have u14 := propagate (13,12,false) h755 u13 (by decide)
  exact conflict h808 u14 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d961 (e : ℕ → ℕ)
    (h472 : Sat e c472)
    (h485 : Sat e c485)
    (h494 : Sat e c494)
    (h498 : Sat e c498)
    (h499 : Sat e c499)
    (h810 : Sat e c810)
    (h938 : Sat e c938)
    : Sat e c961 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (8,4,false) h472 u0 (by decide)
  have u2 := propagate (8,6,false) h485 u1 (by decide)
  have u3 := propagate (8,9,false) h494 u2 (by decide)
  have u4 := propagate (8,11,false) h498 u3 (by decide)
  have u5 := propagate (8,12,false) h499 u4 (by decide)
  have u6 := propagate (12,13,true) h810 u5 (by decide)
  exact conflict h938 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d962 (e : ℕ → ℕ)
    (h130 : Sat e c130)
    (h145 : Sat e c145)
    (h156 : Sat e c156)
    (h163 : Sat e c163)
    (h167 : Sat e c167)
    (h811 : Sat e c811)
    : Sat e c962 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,3,false) h130 u0 (by decide)
  have u2 := propagate (2,5,false) h145 u1 (by decide)
  have u3 := propagate (2,7,false) h156 u2 (by decide)
  have u4 := propagate (2,10,false) h163 u3 (by decide)
  have u5 := propagate (2,13,false) h167 u4 (by decide)
  exact conflict h811 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d963 (e : ℕ → ℕ)
    (h481 : Sat e c481)
    (h492 : Sat e c492)
    (h499 : Sat e c499)
    (h503 : Sat e c503)
    (h923 : Sat e c923)
    (h962 : Sat e c962)
    : Sat e c963 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (8,5,false) h481 u0 (by decide)
  have u2 := propagate (8,7,false) h492 u1 (by decide)
  have u3 := propagate (8,10,false) h499 u2 (by decide)
  have u4 := propagate (8,13,false) h503 u3 (by decide)
  have u5 := propagate (2,12,true) h923 u4 (by decide)
  exact conflict h962 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d964 (e : ℕ → ℕ)
    (h6 : Sat e c6)
    (h23 : Sat e c23)
    (h36 : Sat e c36)
    (h47 : Sat e c47)
    (h48 : Sat e c48)
    (h49 : Sat e c49)
    (h820 : Sat e c820)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    : Sat e c964 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,1,false) h6 u0 (by decide)
  have u2 := propagate (0,4,false) h23 u1 (by decide)
  have u3 := propagate (0,6,false) h36 u2 (by decide)
  have u4 := propagate (0,11,false) h47 u3 (by decide)
  have u5 := propagate (0,12,false) h48 u4 (by decide)
  have u6 := propagate (0,13,false) h49 u5 (by decide)
  have u7 := propagate (9,4,false) h857 u6 (by decide)
  have u8 := propagate (9,6,false) h824 u7 (by decide)
  have u9 := propagate (9,11,false) h885 u8 (by decide)
  have u10 := propagate (9,12,false) h875 u9 (by decide)
  have u11 := propagate (9,13,false) h873 u10 (by decide)
  exact conflict h820 u11 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d965 (e : ℕ → ℕ)
    (h40 : Sat e c40)
    (h54 : Sat e c54)
    (h55 : Sat e c55)
    (h678 : Sat e c678)
    (h687 : Sat e c687)
    (h695 : Sat e c695)
    (h708 : Sat e c708)
    (h718 : Sat e c718)
    (h719 : Sat e c719)
    (h721 : Sat e c721)
    (h806 : Sat e c806)
    (h932 : Sat e c932)
    (h939 : Sat e c939)
    (h953 : Sat e c953)
    (h964 : Sat e c964)
    : Sat e c965 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (12,1,false) h678 u0 (by decide)
  have u2 := propagate (12,3,false) h695 u1 (by decide)
  have u3 := propagate (12,5,false) h708 u2 (by decide)
  have u4 := propagate (12,10,false) h719 u3 (by decide)
  have u5 := propagate (9,8,false) h953 u4 (by decide)
  have u6 := propagate (12,2,false) h687 u5 (by decide)
  have u7 := propagate (12,9,false) h718 u6 (by decide)
  have u8 := propagate (0,2,false) h932 u7 (by decide)
  have u9 := propagate (0,9,false) h964 u8 (by decide)
  have u10 := propagate (0,13,true) h939 u9 (by decide)
  have u11 := propagate (0,6,false) h40 u10 (by decide)
  have u12 := propagate (0,11,false) h54 u11 (by decide)
  have u13 := propagate (0,12,false) h55 u12 (by decide)
  have u14 := propagate (12,13,false) h721 u13 (by decide)
  exact conflict h806 u14 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d967 (e : ℕ → ℕ)
    (h470 : Sat e c470)
    (h483 : Sat e c483)
    (h489 : Sat e c489)
    (h491 : Sat e c491)
    (h492 : Sat e c492)
    (h810 : Sat e c810)
    (h938 : Sat e c938)
    : Sat e c967 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (8,4,false) h470 u0 (by decide)
  have u2 := propagate (8,6,false) h483 u1 (by decide)
  have u3 := propagate (8,9,false) h489 u2 (by decide)
  have u4 := propagate (8,11,false) h491 u3 (by decide)
  have u5 := propagate (8,12,false) h492 u4 (by decide)
  have u6 := propagate (12,13,true) h810 u5 (by decide)
  exact conflict h938 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d968 (e : ℕ → ℕ)
    (h113 : Sat e c113)
    (h117 : Sat e c117)
    (h119 : Sat e c119)
    (h122 : Sat e c122)
    (h795 : Sat e c795)
    (h811 : Sat e c811)
    (h851 : Sat e c851)
    (h909 : Sat e c909)
    (h911 : Sat e c911)
    (h912 : Sat e c912)
    (h962 : Sat e c962)
    : Sat e c968 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,4,false) h912 u0 (by decide)
  have u2 := propagate (2,6,false) h851 u1 (by decide)
  have u3 := propagate (2,11,false) h911 u2 (by decide)
  have u4 := propagate (2,12,false) h962 u3 (by decide)
  have u5 := propagate (2,0,true) h795 u4 (by decide)
  have u6 := propagate (2,3,false) h113 u5 (by decide)
  have u7 := propagate (2,5,false) h909 u6 (by decide)
  have u8 := propagate (2,7,false) h117 u7 (by decide)
  have u9 := propagate (2,10,false) h119 u8 (by decide)
  have u10 := propagate (2,13,false) h122 u9 (by decide)
  exact conflict h811 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d969 (e : ℕ → ℕ)
    (h127 : Sat e c127)
    (h142 : Sat e c142)
    (h153 : Sat e c153)
    (h158 : Sat e c158)
    (h161 : Sat e c161)
    (h811 : Sat e c811)
    : Sat e c969 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,3,false) h127 u0 (by decide)
  have u2 := propagate (2,5,false) h142 u1 (by decide)
  have u3 := propagate (2,7,false) h153 u2 (by decide)
  have u4 := propagate (2,10,false) h158 u3 (by decide)
  have u5 := propagate (2,13,false) h161 u4 (by decide)
  exact conflict h811 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d970 (e : ℕ → ℕ)
    (h739 : Sat e c739)
    (h741 : Sat e c741)
    (h746 : Sat e c746)
    (h747 : Sat e c747)
    (h856 : Sat e c856)
    (h860 : Sat e c860)
    : Sat e c970 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,4,false) h739 u0 (by decide)
  have u2 := propagate (13,6,false) h741 u1 (by decide)
  have u3 := propagate (13,11,false) h746 u2 (by decide)
  have u4 := propagate (13,12,false) h747 u3 (by decide)
  have u5 := propagate (9,5,false) h856 u4 (by decide)
  exact conflict h860 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d971 (e : ℕ → ℕ)
    (h475 : Sat e c475)
    (h488 : Sat e c488)
    (h497 : Sat e c497)
    (h502 : Sat e c502)
    (h810 : Sat e c810)
    (h906 : Sat e c906)
    (h923 : Sat e c923)
    (h934 : Sat e c934)
    (h938 : Sat e c938)
    (h961 : Sat e c961)
    (h962 : Sat e c962)
    (h963 : Sat e c963)
    (h965 : Sat e c965)
    (h969 : Sat e c969)
    : Sat e c971 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,8,false) h969 u0 (by decide)
  have u2 := propagate (2,12,false) h962 u1 (by decide)
  have u3 := propagate (0,4,false) h934 u2 (by decide)
  have u4 := propagate (12,8,false) h965 u3 (by decide)
  have u5 := propagate (12,13,false) h938 u4 (by decide)
  have u6 := propagate (8,5,false) h906 u5 (by decide)
  have u7 := propagate (8,10,false) h961 u6 (by decide)
  have u8 := propagate (8,13,true) h923 u7 (by decide)
  have u9 := propagate (8,4,false) h475 u8 (by decide)
  have u10 := propagate (8,6,false) h488 u9 (by decide)
  have u11 := propagate (8,9,false) h497 u10 (by decide)
  have u12 := propagate (8,11,false) h502 u11 (by decide)
  have u13 := propagate (8,12,false) h963 u12 (by decide)
  exact conflict h810 u13 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d972 (e : ℕ → ℕ)
    (h752 : Sat e c752)
    (h765 : Sat e c765)
    (h779 : Sat e c779)
    (h780 : Sat e c780)
    (h856 : Sat e c856)
    (h860 : Sat e c860)
    : Sat e c972 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,4,false) h752 u0 (by decide)
  have u2 := propagate (13,6,false) h765 u1 (by decide)
  have u3 := propagate (13,11,false) h779 u2 (by decide)
  have u4 := propagate (13,12,false) h780 u3 (by decide)
  have u5 := propagate (9,5,false) h856 u4 (by decide)
  exact conflict h860 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d974 (e : ℕ → ℕ)
    (h931 : Sat e c931)
    (h934 : Sat e c934)
    (h950 : Sat e c950)
    (h965 : Sat e c965)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    : Sat e c974 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,2,false) h970 u0 (by decide)
  have u2 := propagate (13,8,false) h950 u1 (by decide)
  have u3 := propagate (13,9,false) h972 u2 (by decide)
  have u4 := propagate (3,0,false) h931 u3 (by decide)
  have u5 := propagate (0,4,false) h934 u4 (by decide)
  exact conflict h965 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d975 (e : ℕ → ℕ)
    (h231 : Sat e c231)
    (h248 : Sat e c248)
    (h261 : Sat e c261)
    (h270 : Sat e c270)
    (h274 : Sat e c274)
    (h275 : Sat e c275)
    (h276 : Sat e c276)
    (h754 : Sat e c754)
    (h787 : Sat e c787)
    (h808 : Sat e c808)
    (h864 : Sat e c864)
    (h869 : Sat e c869)
    (h902 : Sat e c902)
    (h929 : Sat e c929)
    (h950 : Sat e c950)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    : Sat e c975 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,1,false) h902 u0 (by decide)
  have u2 := propagate (13,2,false) h970 u1 (by decide)
  have u3 := propagate (13,8,false) h950 u2 (by decide)
  have u4 := propagate (13,9,false) h972 u3 (by decide)
  have u5 := propagate (13,11,true) h808 u4 (by decide)
  have u6 := propagate (13,4,false) h754 u5 (by decide)
  have u7 := propagate (4,10,true) h929 u6 (by decide)
  have u8 := propagate (4,0,false) h231 u7 (by decide)
  have u9 := propagate (4,2,false) h248 u8 (by decide)
  have u10 := propagate (4,3,false) h869 u9 (by decide)
  have u11 := propagate (4,7,false) h261 u10 (by decide)
  have u12 := propagate (4,8,false) h864 u11 (by decide)
  have u13 := propagate (4,9,false) h270 u12 (by decide)
  have u14 := propagate (4,11,false) h274 u13 (by decide)
  have u15 := propagate (4,12,false) h275 u14 (by decide)
  have u16 := propagate (4,13,false) h276 u15 (by decide)
  exact conflict h787 u16 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d976 (e : ℕ → ℕ)
    (h231 : Sat e c231)
    (h248 : Sat e c248)
    (h255 : Sat e c255)
    (h261 : Sat e c261)
    (h266 : Sat e c266)
    (h270 : Sat e c270)
    (h274 : Sat e c274)
    (h275 : Sat e c275)
    (h276 : Sat e c276)
    (h787 : Sat e c787)
    : Sat e c976 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,0,false) h231 u0 (by decide)
  have u2 := propagate (4,2,false) h248 u1 (by decide)
  have u3 := propagate (4,3,false) h255 u2 (by decide)
  have u4 := propagate (4,7,false) h261 u3 (by decide)
  have u5 := propagate (4,8,false) h266 u4 (by decide)
  have u6 := propagate (4,9,false) h270 u5 (by decide)
  have u7 := propagate (4,11,false) h274 u6 (by decide)
  have u8 := propagate (4,12,false) h275 u7 (by decide)
  have u9 := propagate (4,13,false) h276 u8 (by decide)
  exact conflict h787 u9 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d977 (e : ℕ → ℕ)
    (h2 : Sat e c2)
    (h20 : Sat e c20)
    (h21 : Sat e c21)
    (h24 : Sat e c24)
    (h25 : Sat e c25)
    (h26 : Sat e c26)
    (h702 : Sat e c702)
    (h799 : Sat e c799)
    (h824 : Sat e c824)
    (h875 : Sat e c875)
    (h876 : Sat e c876)
    (h885 : Sat e c885)
    (h938 : Sat e c938)
    : Sat e c977 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (0,1,false) h2 u0 (by decide)
  have u2 := propagate (0,5,false) h20 u1 (by decide)
  have u3 := propagate (0,6,false) h21 u2 (by decide)
  have u4 := propagate (0,10,false) h24 u3 (by decide)
  have u5 := propagate (0,11,false) h25 u4 (by decide)
  have u6 := propagate (0,12,false) h26 u5 (by decide)
  have u7 := propagate (9,6,false) h824 u6 (by decide)
  have u8 := propagate (9,11,false) h885 u7 (by decide)
  have u9 := propagate (9,12,false) h875 u8 (by decide)
  have u10 := propagate (12,8,true) h876 u9 (by decide)
  have u11 := propagate (12,4,false) h702 u10 (by decide)
  have u12 := propagate (12,13,false) h938 u11 (by decide)
  exact conflict h799 u12 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d978 (e : ℕ → ℕ)
    (h739 : Sat e c739)
    (h749 : Sat e c749)
    (h751 : Sat e c751)
    (h752 : Sat e c752)
    (h754 : Sat e c754)
    (h755 : Sat e c755)
    (h808 : Sat e c808)
    : Sat e c978 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,2,false) h739 u0 (by decide)
  have u2 := propagate (13,6,false) h749 u1 (by decide)
  have u3 := propagate (13,8,false) h751 u2 (by decide)
  have u4 := propagate (13,9,false) h752 u3 (by decide)
  have u5 := propagate (13,11,false) h754 u4 (by decide)
  have u6 := propagate (13,12,false) h755 u5 (by decide)
  exact conflict h808 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d979 (e : ℕ → ℕ)
    (h188 : Sat e c188)
    (h196 : Sat e c196)
    (h199 : Sat e c199)
    (h202 : Sat e c202)
    (h228 : Sat e c228)
    (h234 : Sat e c234)
    (h533 : Sat e c533)
    (h546 : Sat e c546)
    (h821 : Sat e c821)
    (h846 : Sat e c846)
    (h864 : Sat e c864)
    (h869 : Sat e c869)
    (h902 : Sat e c902)
    (h925 : Sat e c925)
    (h932 : Sat e c932)
    (h938 : Sat e c938)
    (h950 : Sat e c950)
    (h964 : Sat e c964)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    (h976 : Sat e c976)
    (h977 : Sat e c977)
    (h978 : Sat e c978)
    : Sat e c979 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,10,false) h199 u0 (by decide)
  have u2 := propagate (4,1,false) h902 u1 (by decide)
  have u3 := propagate (0,2,false) h932 u2 (by decide)
  have u4 := propagate (13,2,false) h970 u3 (by decide)
  have u5 := propagate (3,5,false) h188 u4 (by decide)
  have u6 := propagate (3,7,false) h196 u5 (by decide)
  have u7 := propagate (3,13,false) h202 u6 (by decide)
  have u8 := propagate (13,4,false) h978 u7 (by decide)
  have u9 := propagate (13,8,false) h950 u8 (by decide)
  have u10 := propagate (13,9,false) h972 u9 (by decide)
  have u11 := propagate (4,3,false) h869 u10 (by decide)
  have u12 := propagate (4,8,false) h864 u11 (by decide)
  have u13 := propagate (4,10,false) h976 u12 (by decide)
  have u14 := propagate (9,7,true) h925 u13 (by decide)
  have u15 := propagate (9,5,false) h533 u14 (by decide)
  have u16 := propagate (9,10,false) h546 u15 (by decide)
  have u17 := propagate (0,4,false) h977 u16 (by decide)
  have u18 := propagate (0,9,false) h964 u17 (by decide)
  have u19 := propagate (12,13,false) h938 u18 (by decide)
  have u20 := propagate (4,0,true) h846 u19 (by decide)
  have u21 := propagate (4,7,false) h228 u20 (by decide)
  have u22 := propagate (4,13,false) h234 u21 (by decide)
  exact conflict h821 u22 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d980 (e : ℕ → ℕ)
    (h621 : Sat e c621)
    (h638 : Sat e c638)
    (h659 : Sat e c659)
    (h661 : Sat e c661)
    (h783 : Sat e c783)
    (h790 : Sat e c790)
    (h824 : Sat e c824)
    (h839 : Sat e c839)
    (h841 : Sat e c841)
    (h842 : Sat e c842)
    (h857 : Sat e c857)
    (h885 : Sat e c885)
    (h916 : Sat e c916)
    (h918 : Sat e c918)
    (h950 : Sat e c950)
    (h975 : Sat e c975)
    (h978 : Sat e c978)
    : Sat e c980 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,6,false) h824 u1 (by decide)
  have u3 := propagate (9,11,false) h885 u2 (by decide)
  have u4 := propagate (11,10,false) h842 u3 (by decide)
  have u5 := propagate (13,4,false) h978 u4 (by decide)
  have u6 := propagate (13,12,true) h975 u5 (by decide)
  have u7 := propagate (13,11,false) h783 u6 (by decide)
  have u8 := propagate (11,5,true) h841 u7 (by decide)
  have u9 := propagate (11,0,false) h621 u8 (by decide)
  have u10 := propagate (11,2,false) h638 u9 (by decide)
  have u11 := propagate (13,2,false) h918 u10 (by decide)
  have u12 := propagate (13,8,false) h950 u11 (by decide)
  have u13 := propagate (13,9,false) h916 u12 (by decide)
  have u14 := propagate (11,8,false) h839 u13 (by decide)
  have u15 := propagate (11,9,false) h659 u14 (by decide)
  have u16 := propagate (11,13,false) h661 u15 (by decide)
  exact conflict h790 u16 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d981 (e : ℕ → ℕ)
    (h188 : Sat e c188)
    (h196 : Sat e c196)
    (h199 : Sat e c199)
    (h202 : Sat e c202)
    (h232 : Sat e c232)
    (h249 : Sat e c249)
    (h262 : Sat e c262)
    (h267 : Sat e c267)
    (h271 : Sat e c271)
    (h278 : Sat e c278)
    (h533 : Sat e c533)
    (h546 : Sat e c546)
    (h767 : Sat e c767)
    (h768 : Sat e c768)
    (h809 : Sat e c809)
    (h813 : Sat e c813)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h882 : Sat e c882)
    (h884 : Sat e c884)
    (h885 : Sat e c885)
    (h889 : Sat e c889)
    (h890 : Sat e c890)
    (h902 : Sat e c902)
    (h950 : Sat e c950)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    (h976 : Sat e c976)
    (h978 : Sat e c978)
    (h979 : Sat e c979)
    (h980 : Sat e c980)
    : Sat e c981 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,10,false) h199 u0 (by decide)
  have u2 := propagate (4,1,false) h902 u1 (by decide)
  have u3 := propagate (4,11,true) h979 u2 (by decide)
  have u4 := propagate (4,7,false) h262 u3 (by decide)
  have u5 := propagate (4,10,false) h976 u4 (by decide)
  have u6 := propagate (4,13,false) h278 u5 (by decide)
  have u7 := propagate (13,2,false) h970 u6 (by decide)
  have u8 := propagate (3,5,false) h188 u7 (by decide)
  have u9 := propagate (3,7,false) h196 u8 (by decide)
  have u10 := propagate (3,13,false) h202 u9 (by decide)
  have u11 := propagate (13,4,false) h978 u10 (by decide)
  have u12 := propagate (13,8,false) h950 u11 (by decide)
  have u13 := propagate (13,9,false) h972 u12 (by decide)
  have u14 := propagate (4,0,false) h232 u13 (by decide)
  have u15 := propagate (4,2,false) h249 u14 (by decide)
  have u16 := propagate (4,8,false) h267 u15 (by decide)
  have u17 := propagate (4,9,false) h271 u16 (by decide)
  have u18 := propagate (6,1,false) h890 u17 (by decide)
  have u19 := propagate (6,3,false) h882 u18 (by decide)
  have u20 := propagate (6,4,false) h884 u19 (by decide)
  have u21 := propagate (6,13,false) h889 u20 (by decide)
  have u22 := propagate (9,4,false) h857 u21 (by decide)
  have u23 := propagate (9,11,false) h885 u22 (by decide)
  have u24 := propagate (9,13,false) h873 u23 (by decide)
  have u25 := propagate (9,7,true) h813 u24 (by decide)
  have u26 := propagate (9,5,false) h533 u25 (by decide)
  have u27 := propagate (9,10,false) h546 u26 (by decide)
  have u28 := propagate (13,6,true) h980 u27 (by decide)
  have u29 := propagate (13,11,false) h767 u28 (by decide)
  have u30 := propagate (13,12,false) h768 u29 (by decide)
  exact conflict h809 u30 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d982 (e : ℕ → ℕ)
    (h741 : Sat e c741)
    (h749 : Sat e c749)
    (h764 : Sat e c764)
    (h765 : Sat e c765)
    (h767 : Sat e c767)
    (h768 : Sat e c768)
    (h809 : Sat e c809)
    : Sat e c982 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (13,2,false) h741 u0 (by decide)
  have u2 := propagate (13,4,false) h749 u1 (by decide)
  have u3 := propagate (13,8,false) h764 u2 (by decide)
  have u4 := propagate (13,9,false) h765 u3 (by decide)
  have u5 := propagate (13,11,false) h767 u4 (by decide)
  have u6 := propagate (13,12,false) h768 u5 (by decide)
  exact conflict h809 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d983 (e : ℕ → ℕ)
    (h533 : Sat e c533)
    (h546 : Sat e c546)
    (h980 : Sat e c980)
    : Sat e c983 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,5,false) h533 u0 (by decide)
  have u2 := propagate (9,10,false) h546 u1 (by decide)
  exact conflict h980 u2 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d984 (e : ℕ → ℕ)
    (h188 : Sat e c188)
    (h196 : Sat e c196)
    (h199 : Sat e c199)
    (h202 : Sat e c202)
    (h233 : Sat e c233)
    (h250 : Sat e c250)
    (h263 : Sat e c263)
    (h268 : Sat e c268)
    (h272 : Sat e c272)
    (h277 : Sat e c277)
    (h279 : Sat e c279)
    (h668 : Sat e c668)
    (h670 : Sat e c670)
    (h671 : Sat e c671)
    (h812 : Sat e c812)
    (h815 : Sat e c815)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h902 : Sat e c902)
    (h942 : Sat e c942)
    (h943 : Sat e c943)
    (h944 : Sat e c944)
    (h945 : Sat e c945)
    (h946 : Sat e c946)
    (h947 : Sat e c947)
    (h976 : Sat e c976)
    (h981 : Sat e c981)
    (h982 : Sat e c982)
    (h983 : Sat e c983)
    : Sat e c984 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,6,false) h824 u1 (by decide)
  have u3 := propagate (9,11,false) h885 u2 (by decide)
  have u4 := propagate (9,13,false) h873 u3 (by decide)
  have u5 := propagate (4,12,true) h981 u4 (by decide)
  have u6 := propagate (4,0,false) h233 u5 (by decide)
  have u7 := propagate (4,2,false) h250 u6 (by decide)
  have u8 := propagate (4,8,false) h268 u7 (by decide)
  have u9 := propagate (4,9,false) h272 u8 (by decide)
  have u10 := propagate (3,10,false) h199 u9 (by decide)
  have u11 := propagate (4,10,false) h976 u10 (by decide)
  have u12 := propagate (4,11,false) h277 u11 (by decide)
  have u13 := propagate (3,5,false) h188 u12 (by decide)
  have u14 := propagate (3,7,false) h196 u13 (by decide)
  have u15 := propagate (3,13,false) h202 u14 (by decide)
  have u16 := propagate (4,1,false) h902 u15 (by decide)
  have u17 := propagate (4,7,false) h263 u16 (by decide)
  have u18 := propagate (4,13,false) h279 u17 (by decide)
  have u19 := propagate (13,6,false) h982 u18 (by decide)
  have u20 := propagate (9,7,false) h983 u19 (by decide)
  have u21 := propagate (11,0,false) h944 u20 (by decide)
  have u22 := propagate (11,2,false) h946 u21 (by decide)
  have u23 := propagate (11,5,false) h942 u22 (by decide)
  have u24 := propagate (9,12,false) h875 u23 (by decide)
  have u25 := propagate (11,1,false) h947 u24 (by decide)
  have u26 := propagate (11,3,false) h945 u25 (by decide)
  have u27 := propagate (11,4,false) h943 u26 (by decide)
  have u28 := propagate (11,13,true) h815 u27 (by decide)
  have u29 := propagate (11,8,false) h668 u28 (by decide)
  have u30 := propagate (11,9,false) h670 u29 (by decide)
  have u31 := propagate (11,10,false) h671 u30 (by decide)
  exact conflict h812 u31 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d985 (e : ℕ → ℕ)
    (h626 : Sat e c626)
    (h643 : Sat e c643)
    (h661 : Sat e c661)
    (h668 : Sat e c668)
    (h670 : Sat e c670)
    (h671 : Sat e c671)
    (h812 : Sat e c812)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h885 : Sat e c885)
    : Sat e c985 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,6,false) h824 u1 (by decide)
  have u3 := propagate (9,11,false) h885 u2 (by decide)
  have u4 := propagate (9,13,false) h873 u3 (by decide)
  have u5 := propagate (11,0,false) h626 u4 (by decide)
  have u6 := propagate (11,2,false) h643 u5 (by decide)
  have u7 := propagate (11,5,false) h661 u6 (by decide)
  have u8 := propagate (11,8,false) h668 u7 (by decide)
  have u9 := propagate (11,9,false) h670 u8 (by decide)
  have u10 := propagate (11,10,false) h671 u9 (by decide)
  exact conflict h812 u10 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d986 (e : ℕ → ℕ)
    (h233 : Sat e c233)
    (h250 : Sat e c250)
    (h268 : Sat e c268)
    (h272 : Sat e c272)
    (h275 : Sat e c275)
    (h277 : Sat e c277)
    (h815 : Sat e c815)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h943 : Sat e c943)
    (h945 : Sat e c945)
    (h947 : Sat e c947)
    (h985 : Sat e c985)
    : Sat e c986 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,0,false) h233 u0 (by decide)
  have u2 := propagate (4,2,false) h250 u1 (by decide)
  have u3 := propagate (4,8,false) h268 u2 (by decide)
  have u4 := propagate (4,9,false) h272 u3 (by decide)
  have u5 := propagate (4,10,false) h275 u4 (by decide)
  have u6 := propagate (4,11,false) h277 u5 (by decide)
  have u7 := propagate (9,4,false) h857 u6 (by decide)
  have u8 := propagate (9,12,false) h875 u7 (by decide)
  have u9 := propagate (9,13,false) h873 u8 (by decide)
  have u10 := propagate (11,1,false) h947 u9 (by decide)
  have u11 := propagate (11,3,false) h945 u10 (by decide)
  have u12 := propagate (11,4,false) h943 u11 (by decide)
  have u13 := propagate (11,13,false) h985 u12 (by decide)
  exact conflict h815 u13 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d987 (e : ℕ → ℕ)
    (h235 : Sat e c235)
    (h245 : Sat e c245)
    (h248 : Sat e c248)
    (h249 : Sat e c249)
    (h250 : Sat e c250)
    (h251 : Sat e c251)
    (h747 : Sat e c747)
    (h777 : Sat e c777)
    (h780 : Sat e c780)
    (h821 : Sat e c821)
    : Sat e c987 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,1,false) h235 u0 (by decide)
  have u2 := propagate (4,7,false) h245 u1 (by decide)
  have u3 := propagate (4,10,false) h248 u2 (by decide)
  have u4 := propagate (4,11,false) h249 u3 (by decide)
  have u5 := propagate (4,12,false) h250 u4 (by decide)
  have u6 := propagate (4,13,false) h251 u5 (by decide)
  have u7 := propagate (13,2,false) h747 u6 (by decide)
  have u8 := propagate (13,8,false) h777 u7 (by decide)
  have u9 := propagate (13,9,false) h780 u8 (by decide)
  exact conflict h821 u9 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d988 (e : ℕ → ℕ)
    (h228 : Sat e c228)
    (h245 : Sat e c245)
    (h259 : Sat e c259)
    (h260 : Sat e c260)
    (h261 : Sat e c261)
    (h263 : Sat e c263)
    (h813 : Sat e c813)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h882 : Sat e c882)
    (h884 : Sat e c884)
    (h885 : Sat e c885)
    (h889 : Sat e c889)
    (h890 : Sat e c890)
    : Sat e c988 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,0,false) h228 u0 (by decide)
  have u2 := propagate (4,2,false) h245 u1 (by decide)
  have u3 := propagate (4,8,false) h259 u2 (by decide)
  have u4 := propagate (4,9,false) h260 u3 (by decide)
  have u5 := propagate (4,10,false) h261 u4 (by decide)
  have u6 := propagate (4,12,false) h263 u5 (by decide)
  have u7 := propagate (6,1,false) h890 u6 (by decide)
  have u8 := propagate (6,3,false) h882 u7 (by decide)
  have u9 := propagate (6,4,false) h884 u8 (by decide)
  have u10 := propagate (6,13,false) h889 u9 (by decide)
  have u11 := propagate (9,4,false) h857 u10 (by decide)
  have u12 := propagate (9,11,false) h885 u11 (by decide)
  have u13 := propagate (9,13,false) h873 u12 (by decide)
  exact conflict h813 u13 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d989 (e : ℕ → ℕ)
    (h239 : Sat e c239)
    (h260 : Sat e c260)
    (h270 : Sat e c270)
    (h271 : Sat e c271)
    (h272 : Sat e c272)
    (h273 : Sat e c273)
    (h747 : Sat e c747)
    (h777 : Sat e c777)
    (h780 : Sat e c780)
    (h821 : Sat e c821)
    : Sat e c989 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,1,false) h239 u0 (by decide)
  have u2 := propagate (4,7,false) h260 u1 (by decide)
  have u3 := propagate (4,10,false) h270 u2 (by decide)
  have u4 := propagate (4,11,false) h271 u3 (by decide)
  have u5 := propagate (4,12,false) h272 u4 (by decide)
  have u6 := propagate (4,13,false) h273 u5 (by decide)
  have u7 := propagate (13,2,false) h747 u6 (by decide)
  have u8 := propagate (13,8,false) h777 u7 (by decide)
  have u9 := propagate (13,9,false) h780 u8 (by decide)
  exact conflict h821 u9 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d990 (e : ℕ → ℕ)
    (h232 : Sat e c232)
    (h234 : Sat e c234)
    (h813 : Sat e c813)
    (h821 : Sat e c821)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h882 : Sat e c882)
    (h884 : Sat e c884)
    (h885 : Sat e c885)
    (h889 : Sat e c889)
    (h890 : Sat e c890)
    (h950 : Sat e c950)
    (h951 : Sat e c951)
    (h952 : Sat e c952)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    (h986 : Sat e c986)
    (h988 : Sat e c988)
    (h989 : Sat e c989)
    : Sat e c990 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,1,false) h952 u0 (by decide)
  have u2 := propagate (4,7,false) h988 u1 (by decide)
  have u3 := propagate (13,12,true) h951 u2 (by decide)
  have u4 := propagate (4,9,false) h989 u3 (by decide)
  have u5 := propagate (4,12,false) h986 u4 (by decide)
  have u6 := propagate (6,1,false) h890 u5 (by decide)
  have u7 := propagate (6,3,false) h882 u6 (by decide)
  have u8 := propagate (6,4,false) h884 u7 (by decide)
  have u9 := propagate (6,13,false) h889 u8 (by decide)
  have u10 := propagate (9,4,false) h857 u9 (by decide)
  have u11 := propagate (9,11,false) h885 u10 (by decide)
  have u12 := propagate (9,13,false) h873 u11 (by decide)
  have u13 := propagate (4,0,true) h813 u12 (by decide)
  have u14 := propagate (4,11,false) h232 u13 (by decide)
  have u15 := propagate (4,13,false) h234 u14 (by decide)
  have u16 := propagate (13,2,false) h970 u15 (by decide)
  have u17 := propagate (13,8,false) h950 u16 (by decide)
  have u18 := propagate (13,9,false) h972 u17 (by decide)
  exact conflict h821 u18 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d991 (e : ℕ → ℕ)
    (h475 : Sat e c475)
    (h488 : Sat e c488)
    (h497 : Sat e c497)
    (h502 : Sat e c502)
    (h503 : Sat e c503)
    (h673 : Sat e c673)
    (h689 : Sat e c689)
    (h810 : Sat e c810)
    (h848 : Sat e c848)
    (h906 : Sat e c906)
    (h931 : Sat e c931)
    (h938 : Sat e c938)
    (h941 : Sat e c941)
    (h948 : Sat e c948)
    (h950 : Sat e c950)
    (h961 : Sat e c961)
    (h967 : Sat e c967)
    (h968 : Sat e c968)
    (h969 : Sat e c969)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    : Sat e c991 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,8,false) h969 u0 (by decide)
  have u2 := propagate (13,2,false) h970 u1 (by decide)
  have u3 := propagate (13,8,false) h950 u2 (by decide)
  have u4 := propagate (13,9,false) h972 u3 (by decide)
  have u5 := propagate (3,0,false) h931 u4 (by decide)
  have u6 := propagate (3,8,false) h848 u5 (by decide)
  have u7 := propagate (12,2,true) h948 u6 (by decide)
  have u8 := propagate (12,1,false) h673 u7 (by decide)
  have u9 := propagate (12,5,false) h941 u8 (by decide)
  have u10 := propagate (12,10,false) h689 u9 (by decide)
  have u11 := propagate (12,13,false) h938 u10 (by decide)
  have u12 := propagate (8,5,false) h906 u11 (by decide)
  have u13 := propagate (8,7,false) h967 u12 (by decide)
  have u14 := propagate (8,10,false) h961 u13 (by decide)
  have u15 := propagate (8,13,true) h968 u14 (by decide)
  have u16 := propagate (8,4,false) h475 u15 (by decide)
  have u17 := propagate (8,6,false) h488 u16 (by decide)
  have u18 := propagate (8,9,false) h497 u17 (by decide)
  have u19 := propagate (8,11,false) h502 u18 (by decide)
  have u20 := propagate (8,12,false) h503 u19 (by decide)
  exact conflict h810 u20 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d992 (e : ℕ → ℕ)
    (h113 : Sat e c113)
    (h175 : Sat e c175)
    (h199 : Sat e c199)
    (h210 : Sat e c210)
    (h214 : Sat e c214)
    (h218 : Sat e c218)
    (h219 : Sat e c219)
    (h679 : Sat e c679)
    (h688 : Sat e c688)
    (h722 : Sat e c722)
    (h794 : Sat e c794)
    (h851 : Sat e c851)
    (h911 : Sat e c911)
    (h912 : Sat e c912)
    (h934 : Sat e c934)
    (h938 : Sat e c938)
    (h941 : Sat e c941)
    (h962 : Sat e c962)
    (h965 : Sat e c965)
    (h967 : Sat e c967)
    (h971 : Sat e c971)
    (h991 : Sat e c991)
    : Sat e c992 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,0,false) h175 u0 (by decide)
  have u2 := propagate (3,6,false) h199 u1 (by decide)
  have u3 := propagate (3,8,false) h210 u2 (by decide)
  have u4 := propagate (3,11,false) h218 u3 (by decide)
  have u5 := propagate (3,12,false) h219 u4 (by decide)
  have u6 := propagate (3,9,false) h214 u5 (by decide)
  have u7 := propagate (0,4,false) h934 u6 (by decide)
  have u8 := propagate (12,8,false) h965 u7 (by decide)
  have u9 := propagate (12,9,true) h991 u8 (by decide)
  have u10 := propagate (12,1,false) h679 u9 (by decide)
  have u11 := propagate (12,5,false) h941 u10 (by decide)
  have u12 := propagate (12,10,false) h722 u11 (by decide)
  have u13 := propagate (8,7,false) h967 u12 (by decide)
  have u14 := propagate (2,0,true) h971 u13 (by decide)
  have u15 := propagate (2,4,false) h912 u14 (by decide)
  have u16 := propagate (2,6,false) h851 u15 (by decide)
  have u17 := propagate (2,11,false) h911 u16 (by decide)
  have u18 := propagate (2,12,false) h962 u17 (by decide)
  have u19 := propagate (12,2,false) h688 u18 (by decide)
  have u20 := propagate (12,13,false) h938 u19 (by decide)
  have u21 := propagate (2,3,true) h794 u20 (by decide)
  exact conflict h113 u21 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d994 (e : ℕ → ℕ)
    (h475 : Sat e c475)
    (h488 : Sat e c488)
    (h497 : Sat e c497)
    (h502 : Sat e c502)
    (h503 : Sat e c503)
    (h810 : Sat e c810)
    (h938 : Sat e c938)
    : Sat e c994 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (8,4,false) h475 u0 (by decide)
  have u2 := propagate (8,6,false) h488 u1 (by decide)
  have u3 := propagate (8,9,false) h497 u2 (by decide)
  have u4 := propagate (8,11,false) h502 u3 (by decide)
  have u5 := propagate (8,12,false) h503 u4 (by decide)
  have u6 := propagate (12,13,true) h810 u5 (by decide)
  exact conflict h938 u6 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d995 (e : ℕ → ℕ)
    (h113 : Sat e c113)
    (h115 : Sat e c115)
    (h117 : Sat e c117)
    (h119 : Sat e c119)
    (h122 : Sat e c122)
    (h811 : Sat e c811)
    : Sat e c995 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,3,false) h113 u0 (by decide)
  have u2 := propagate (2,5,false) h115 u1 (by decide)
  have u3 := propagate (2,7,false) h117 u2 (by decide)
  have u4 := propagate (2,10,false) h119 u3 (by decide)
  have u5 := propagate (2,13,false) h122 u4 (by decide)
  exact conflict h811 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d996 (e : ℕ → ℕ)
    (h754 : Sat e c754)
    (h848 : Sat e c848)
    (h855 : Sat e c855)
    (h902 : Sat e c902)
    (h911 : Sat e c911)
    (h912 : Sat e c912)
    (h929 : Sat e c929)
    (h930 : Sat e c930)
    (h931 : Sat e c931)
    (h950 : Sat e c950)
    (h962 : Sat e c962)
    (h969 : Sat e c969)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    (h976 : Sat e c976)
    (h995 : Sat e c995)
    : Sat e c996 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,0,false) h995 u0 (by decide)
  have u2 := propagate (2,4,false) h912 u1 (by decide)
  have u3 := propagate (2,8,false) h969 u2 (by decide)
  have u4 := propagate (2,11,false) h911 u3 (by decide)
  have u5 := propagate (2,12,false) h962 u4 (by decide)
  have u6 := propagate (13,2,false) h970 u5 (by decide)
  have u7 := propagate (13,8,false) h950 u6 (by decide)
  have u8 := propagate (13,9,false) h972 u7 (by decide)
  have u9 := propagate (3,0,false) h931 u8 (by decide)
  have u10 := propagate (3,8,false) h848 u9 (by decide)
  have u11 := propagate (3,10,false) h855 u10 (by decide)
  have u12 := propagate (4,1,false) h902 u11 (by decide)
  have u13 := propagate (4,10,false) h976 u12 (by decide)
  have u14 := propagate (13,11,true) h930 u13 (by decide)
  have u15 := propagate (13,4,false) h754 u14 (by decide)
  exact conflict h929 u15 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d998 (e : ℕ → ℕ)
    (h172 : Sat e c172)
    (h196 : Sat e c196)
    (h203 : Sat e c203)
    (h204 : Sat e c204)
    (h206 : Sat e c206)
    (h207 : Sat e c207)
    (h968 : Sat e c968)
    (h969 : Sat e c969)
    : Sat e c998 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,0,false) h172 u0 (by decide)
  have u2 := propagate (3,6,false) h196 u1 (by decide)
  have u3 := propagate (3,8,false) h203 u2 (by decide)
  have u4 := propagate (3,9,false) h204 u3 (by decide)
  have u5 := propagate (3,11,false) h206 u4 (by decide)
  have u6 := propagate (3,12,false) h207 u5 (by decide)
  have u7 := propagate (2,8,true) h968 u6 (by decide)
  exact conflict h969 u7 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d999 (e : ℕ → ℕ)
    (h228 : Sat e c228)
    (h245 : Sat e c245)
    (h260 : Sat e c260)
    (h262 : Sat e c262)
    (h263 : Sat e c263)
    (h741 : Sat e c741)
    (h749 : Sat e c749)
    (h764 : Sat e c764)
    (h765 : Sat e c765)
    (h848 : Sat e c848)
    (h855 : Sat e c855)
    (h864 : Sat e c864)
    (h865 : Sat e c865)
    (h867 : Sat e c867)
    (h868 : Sat e c868)
    (h869 : Sat e c869)
    (h872 : Sat e c872)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h902 : Sat e c902)
    (h906 : Sat e c906)
    (h911 : Sat e c911)
    (h912 : Sat e c912)
    (h931 : Sat e c931)
    (h938 : Sat e c938)
    (h961 : Sat e c961)
    (h962 : Sat e c962)
    (h967 : Sat e c967)
    (h969 : Sat e c969)
    (h976 : Sat e c976)
    (h982 : Sat e c982)
    (h994 : Sat e c994)
    (h995 : Sat e c995)
    (h998 : Sat e c998)
    : Sat e c999 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (2,0,false) h995 u0 (by decide)
  have u2 := propagate (2,4,false) h912 u1 (by decide)
  have u3 := propagate (2,8,false) h969 u2 (by decide)
  have u4 := propagate (2,11,false) h911 u3 (by decide)
  have u5 := propagate (2,12,false) h962 u4 (by decide)
  have u6 := propagate (13,2,false) h741 u5 (by decide)
  have u7 := propagate (13,8,false) h764 u6 (by decide)
  have u8 := propagate (13,9,false) h765 u7 (by decide)
  have u9 := propagate (3,0,false) h931 u8 (by decide)
  have u10 := propagate (12,13,false) h938 u9 (by decide)
  have u11 := propagate (8,5,false) h906 u10 (by decide)
  have u12 := propagate (8,7,false) h967 u11 (by decide)
  have u13 := propagate (8,10,false) h961 u12 (by decide)
  have u14 := propagate (8,13,false) h994 u13 (by decide)
  have u15 := propagate (3,7,false) h998 u14 (by decide)
  have u16 := propagate (3,8,false) h848 u15 (by decide)
  have u17 := propagate (3,10,false) h855 u16 (by decide)
  have u18 := propagate (4,1,false) h902 u17 (by decide)
  have u19 := propagate (4,10,false) h976 u18 (by decide)
  have u20 := propagate (4,7,true) h982 u19 (by decide)
  have u21 := propagate (4,0,false) h228 u20 (by decide)
  have u22 := propagate (4,2,false) h245 u21 (by decide)
  have u23 := propagate (13,4,false) h749 u22 (by decide)
  have u24 := propagate (4,3,false) h869 u23 (by decide)
  have u25 := propagate (4,8,false) h864 u24 (by decide)
  have u26 := propagate (4,9,false) h260 u25 (by decide)
  have u27 := propagate (4,11,false) h262 u26 (by decide)
  have u28 := propagate (4,12,false) h263 u27 (by decide)
  have u29 := propagate (2,3,true) h867 u28 (by decide)
  have u30 := propagate (9,11,false) h885 u29 (by decide)
  have u31 := propagate (9,12,false) h875 u30 (by decide)
  have u32 := propagate (9,13,false) h873 u31 (by decide)
  have u33 := propagate (12,4,false) h868 u32 (by decide)
  have u34 := propagate (8,4,false) h865 u33 (by decide)
  exact conflict h872 u34 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1000 (e : ℕ → ℕ)
    (h234 : Sat e c234)
    (h251 : Sat e c251)
    (h264 : Sat e c264)
    (h273 : Sat e c273)
    (h276 : Sat e c276)
    (h278 : Sat e c278)
    (h279 : Sat e c279)
    (h546 : Sat e c546)
    (h741 : Sat e c741)
    (h749 : Sat e c749)
    (h764 : Sat e c764)
    (h765 : Sat e c765)
    (h804 : Sat e c804)
    (h813 : Sat e c813)
    (h857 : Sat e c857)
    (h864 : Sat e c864)
    (h873 : Sat e c873)
    (h882 : Sat e c882)
    (h884 : Sat e c884)
    (h885 : Sat e c885)
    (h889 : Sat e c889)
    (h890 : Sat e c890)
    (h999 : Sat e c999)
    : Sat e c1000 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,13,true) h999 u0 (by decide)
  have u2 := propagate (4,0,false) h234 u1 (by decide)
  have u3 := propagate (4,2,false) h251 u2 (by decide)
  have u4 := propagate (13,2,false) h741 u3 (by decide)
  have u5 := propagate (13,4,false) h749 u4 (by decide)
  have u6 := propagate (13,8,false) h764 u5 (by decide)
  have u7 := propagate (13,9,false) h765 u6 (by decide)
  have u8 := propagate (4,8,false) h864 u7 (by decide)
  have u9 := propagate (4,9,false) h273 u8 (by decide)
  have u10 := propagate (4,10,false) h276 u9 (by decide)
  have u11 := propagate (4,12,false) h279 u10 (by decide)
  have u12 := propagate (6,1,false) h890 u11 (by decide)
  have u13 := propagate (6,3,false) h882 u12 (by decide)
  have u14 := propagate (6,4,false) h884 u13 (by decide)
  have u15 := propagate (6,13,false) h889 u14 (by decide)
  have u16 := propagate (9,4,false) h857 u15 (by decide)
  have u17 := propagate (9,11,false) h885 u16 (by decide)
  have u18 := propagate (9,13,false) h873 u17 (by decide)
  have u19 := propagate (9,7,true) h813 u18 (by decide)
  have u20 := propagate (4,7,false) h264 u19 (by decide)
  have u21 := propagate (4,11,false) h278 u20 (by decide)
  have u22 := propagate (9,10,true) h804 u21 (by decide)
  exact conflict h546 u22 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1001 (e : ℕ → ℕ)
    (h533 : Sat e c533)
    (h546 : Sat e c546)
    (h659 : Sat e c659)
    (h755 : Sat e c755)
    (h783 : Sat e c783)
    (h816 : Sat e c816)
    (h838 : Sat e c838)
    (h839 : Sat e c839)
    (h842 : Sat e c842)
    (h848 : Sat e c848)
    (h855 : Sat e c855)
    (h864 : Sat e c864)
    (h906 : Sat e c906)
    (h911 : Sat e c911)
    (h912 : Sat e c912)
    (h931 : Sat e c931)
    (h938 : Sat e c938)
    (h947 : Sat e c947)
    (h950 : Sat e c950)
    (h961 : Sat e c961)
    (h962 : Sat e c962)
    (h967 : Sat e c967)
    (h969 : Sat e c969)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    (h976 : Sat e c976)
    (h985 : Sat e c985)
    (h987 : Sat e c987)
    (h990 : Sat e c990)
    (h994 : Sat e c994)
    (h995 : Sat e c995)
    (h996 : Sat e c996)
    (h1000 : Sat e c1000)
    : Sat e c1001 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (11,1,false) h947 u0 (by decide)
  have u2 := propagate (12,13,false) h938 u1 (by decide)
  have u3 := propagate (8,5,false) h906 u2 (by decide)
  have u4 := propagate (8,7,false) h967 u3 (by decide)
  have u5 := propagate (8,10,false) h961 u4 (by decide)
  have u6 := propagate (8,13,false) h994 u5 (by decide)
  have u7 := propagate (13,6,false) h1000 u6 (by decide)
  have u8 := propagate (13,12,true) h996 u7 (by decide)
  have u9 := propagate (13,4,false) h755 u8 (by decide)
  have u10 := propagate (4,2,false) h987 u9 (by decide)
  have u11 := propagate (13,2,false) h970 u10 (by decide)
  have u12 := propagate (13,8,false) h950 u11 (by decide)
  have u13 := propagate (13,9,false) h972 u12 (by decide)
  have u14 := propagate (4,8,false) h864 u13 (by decide)
  have u15 := propagate (2,0,false) h995 u14 (by decide)
  have u16 := propagate (2,4,false) h912 u15 (by decide)
  have u17 := propagate (2,8,false) h969 u16 (by decide)
  have u18 := propagate (2,11,false) h911 u17 (by decide)
  have u19 := propagate (2,12,false) h962 u18 (by decide)
  have u20 := propagate (3,0,false) h931 u19 (by decide)
  have u21 := propagate (3,8,false) h848 u20 (by decide)
  have u22 := propagate (3,10,false) h855 u21 (by decide)
  have u23 := propagate (4,10,false) h976 u22 (by decide)
  have u24 := propagate (9,7,true) h990 u23 (by decide)
  have u25 := propagate (9,5,false) h533 u24 (by decide)
  have u26 := propagate (9,10,false) h546 u25 (by decide)
  have u27 := propagate (11,10,false) h842 u26 (by decide)
  have u28 := propagate (11,13,false) h985 u27 (by decide)
  have u29 := propagate (13,11,false) h783 u28 (by decide)
  have u30 := propagate (11,5,true) h816 u29 (by decide)
  have u31 := propagate (11,8,false) h839 u30 (by decide)
  have u32 := propagate (11,9,true) h838 u31 (by decide)
  exact conflict h659 u32 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1002 (e : ℕ → ℕ)
    (h673 : Sat e c673)
    (h679 : Sat e c679)
    (h817 : Sat e c817)
    (h824 : Sat e c824)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h1001 : Sat e c1001)
    : Sat e c1002 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,6,false) h824 u1 (by decide)
  have u3 := propagate (9,11,false) h885 u2 (by decide)
  have u4 := propagate (9,12,false) h875 u3 (by decide)
  have u5 := propagate (9,13,false) h873 u4 (by decide)
  have u6 := propagate (12,1,true) h1001 u5 (by decide)
  have u7 := propagate (12,2,false) h673 u6 (by decide)
  have u8 := propagate (12,9,false) h679 u7 (by decide)
  exact conflict h817 u8 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1005 (e : ℕ → ℕ)
    (h292 : Sat e c292)
    (h308 : Sat e c308)
    (h312 : Sat e c312)
    (h313 : Sat e c313)
    (h314 : Sat e c314)
    (h819 : Sat e c819)
    (h827 : Sat e c827)
    (h835 : Sat e c835)
    (h857 : Sat e c857)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h950 : Sat e c950)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    : Sat e c1005 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,4,false) h857 u0 (by decide)
  have u2 := propagate (9,11,false) h885 u1 (by decide)
  have u3 := propagate (9,12,false) h875 u2 (by decide)
  have u4 := propagate (5,1,false) h292 u3 (by decide)
  have u5 := propagate (5,4,false) h308 u4 (by decide)
  have u6 := propagate (5,11,false) h312 u5 (by decide)
  have u7 := propagate (5,12,false) h313 u6 (by decide)
  have u8 := propagate (5,13,false) h314 u7 (by decide)
  have u9 := propagate (13,2,false) h970 u8 (by decide)
  have u10 := propagate (13,5,false) h827 u9 (by decide)
  have u11 := propagate (13,8,false) h950 u10 (by decide)
  have u12 := propagate (13,9,false) h972 u11 (by decide)
  have u13 := propagate (13,10,true) h819 u12 (by decide)
  exact conflict h835 u13 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1006 (e : ℕ → ℕ)
    (h399 : Sat e c399)
    (h416 : Sat e c416)
    (h423 : Sat e c423)
    (h434 : Sat e c434)
    (h443 : Sat e c443)
    (h444 : Sat e c444)
    (h818 : Sat e c818)
    (h824 : Sat e c824)
    (h829 : Sat e c829)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    : Sat e c1006 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (7,1,false) h399 u0 (by decide)
  have u2 := propagate (7,3,false) h416 u1 (by decide)
  have u3 := propagate (7,4,false) h423 u2 (by decide)
  have u4 := propagate (7,6,false) h434 u3 (by decide)
  have u5 := propagate (7,11,false) h443 u4 (by decide)
  have u6 := propagate (7,12,false) h444 u5 (by decide)
  have u7 := propagate (9,0,false) h829 u6 (by decide)
  have u8 := propagate (9,4,false) h857 u7 (by decide)
  have u9 := propagate (9,6,false) h824 u8 (by decide)
  have u10 := propagate (9,11,false) h885 u9 (by decide)
  have u11 := propagate (9,12,false) h875 u10 (by decide)
  have u12 := propagate (9,13,false) h873 u11 (by decide)
  exact conflict h818 u12 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1007 (e : ℕ → ℕ)
    (h192 : Sat e c192)
    (h199 : Sat e c199)
    (h205 : Sat e c205)
    (h218 : Sat e c218)
    (h219 : Sat e c219)
    (h220 : Sat e c220)
    (h231 : Sat e c231)
    (h248 : Sat e c248)
    (h255 : Sat e c255)
    (h261 : Sat e c261)
    (h266 : Sat e c266)
    (h270 : Sat e c270)
    (h274 : Sat e c274)
    (h275 : Sat e c275)
    (h276 : Sat e c276)
    (h546 : Sat e c546)
    (h787 : Sat e c787)
    (h804 : Sat e c804)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h915 : Sat e c915)
    (h1005 : Sat e c1005)
    (h1006 : Sat e c1006)
    : Sat e c1007 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,0,false) h231 u0 (by decide)
  have u2 := propagate (4,2,false) h248 u1 (by decide)
  have u3 := propagate (4,3,false) h255 u2 (by decide)
  have u4 := propagate (4,7,false) h261 u3 (by decide)
  have u5 := propagate (4,8,false) h266 u4 (by decide)
  have u6 := propagate (4,9,false) h270 u5 (by decide)
  have u7 := propagate (4,11,false) h274 u6 (by decide)
  have u8 := propagate (4,12,false) h275 u7 (by decide)
  have u9 := propagate (4,13,false) h276 u8 (by decide)
  have u10 := propagate (3,10,true) h787 u9 (by decide)
  have u11 := propagate (3,5,false) h192 u10 (by decide)
  have u12 := propagate (3,6,false) h199 u11 (by decide)
  have u13 := propagate (3,7,false) h205 u12 (by decide)
  have u14 := propagate (3,11,false) h218 u13 (by decide)
  have u15 := propagate (3,12,false) h219 u14 (by decide)
  have u16 := propagate (3,13,false) h220 u15 (by decide)
  have u17 := propagate (5,3,false) h1005 u16 (by decide)
  have u18 := propagate (7,9,false) h1006 u17 (by decide)
  have u19 := propagate (9,4,false) h857 u18 (by decide)
  have u20 := propagate (9,13,false) h873 u19 (by decide)
  have u21 := propagate (9,10,true) h804 u20 (by decide)
  have u22 := propagate (9,7,false) h546 u21 (by decide)
  exact conflict h915 u22 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1008 (e : ℕ → ℕ)
    (h689 : Sat e c689)
    (h697 : Sat e c697)
    (h722 : Sat e c722)
    (h796 : Sat e c796)
    (h868 : Sat e c868)
    (h873 : Sat e c873)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h938 : Sat e c938)
    (h941 : Sat e c941)
    (h1002 : Sat e c1002)
    (h1007 : Sat e c1007)
    : Sat e c1008 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,10,false) h1007 u0 (by decide)
  have u2 := propagate (12,5,false) h941 u1 (by decide)
  have u3 := propagate (12,10,true) h1002 u2 (by decide)
  have u4 := propagate (12,2,false) h689 u3 (by decide)
  have u5 := propagate (12,3,false) h697 u4 (by decide)
  have u6 := propagate (9,11,false) h885 u5 (by decide)
  have u7 := propagate (9,12,false) h875 u6 (by decide)
  have u8 := propagate (9,13,false) h873 u7 (by decide)
  have u9 := propagate (12,4,false) h868 u8 (by decide)
  have u10 := propagate (12,9,false) h722 u9 (by decide)
  have u11 := propagate (12,13,false) h938 u10 (by decide)
  exact conflict h796 u11 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1009 (e : ℕ → ℕ)
    (h194 : Sat e c194)
    (h207 : Sat e c207)
    (h219 : Sat e c219)
    (h223 : Sat e c223)
    (h821 : Sat e c821)
    (h902 : Sat e c902)
    (h924 : Sat e c924)
    (h950 : Sat e c950)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    (h976 : Sat e c976)
    (h978 : Sat e c978)
    (h986 : Sat e c986)
    (h988 : Sat e c988)
    : Sat e c1009 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,10,false) h219 u0 (by decide)
  have u2 := propagate (4,1,false) h902 u1 (by decide)
  have u3 := propagate (4,7,false) h988 u2 (by decide)
  have u4 := propagate (4,10,false) h976 u3 (by decide)
  have u5 := propagate (4,12,false) h986 u4 (by decide)
  have u6 := propagate (4,13,false) h924 u5 (by decide)
  have u7 := propagate (13,2,false) h970 u6 (by decide)
  have u8 := propagate (3,5,false) h194 u7 (by decide)
  have u9 := propagate (3,7,false) h207 u8 (by decide)
  have u10 := propagate (3,13,false) h223 u9 (by decide)
  have u11 := propagate (13,4,false) h978 u10 (by decide)
  have u12 := propagate (13,8,false) h950 u11 (by decide)
  have u13 := propagate (13,9,false) h972 u12 (by decide)
  exact conflict h821 u13 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1010 (e : ℕ → ℕ)
    (h193 : Sat e c193)
    (h206 : Sat e c206)
    (h222 : Sat e c222)
    (h678 : Sat e c678)
    (h687 : Sat e c687)
    (h695 : Sat e c695)
    (h708 : Sat e c708)
    (h718 : Sat e c718)
    (h719 : Sat e c719)
    (h754 : Sat e c754)
    (h755 : Sat e c755)
    (h808 : Sat e c808)
    (h924 : Sat e c924)
    (h925 : Sat e c925)
    (h931 : Sat e c931)
    (h950 : Sat e c950)
    (h952 : Sat e c952)
    (h953 : Sat e c953)
    (h959 : Sat e c959)
    (h965 : Sat e c965)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    (h979 : Sat e c979)
    (h982 : Sat e c982)
    (h986 : Sat e c986)
    (h988 : Sat e c988)
    (h992 : Sat e c992)
    (h1007 : Sat e c1007)
    (h1008 : Sat e c1008)
    (h1009 : Sat e c1009)
    : Sat e c1010 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,10,false) h1007 u0 (by decide)
  have u2 := propagate (4,12,false) h986 u1 (by decide)
  have u3 := propagate (13,2,false) h970 u2 (by decide)
  have u4 := propagate (13,9,false) h972 u3 (by decide)
  have u5 := propagate (0,4,false) h959 u4 (by decide)
  have u6 := propagate (13,8,false) h950 u5 (by decide)
  have u7 := propagate (3,0,false) h931 u6 (by decide)
  have u8 := propagate (4,1,false) h952 u7 (by decide)
  have u9 := propagate (12,8,true) h1008 u8 (by decide)
  have u10 := propagate (12,1,false) h678 u9 (by decide)
  have u11 := propagate (12,3,false) h695 u10 (by decide)
  have u12 := propagate (12,5,false) h708 u11 (by decide)
  have u13 := propagate (12,10,false) h719 u12 (by decide)
  have u14 := propagate (9,8,false) h953 u13 (by decide)
  have u15 := propagate (12,2,false) h687 u14 (by decide)
  have u16 := propagate (12,9,false) h718 u15 (by decide)
  have u17 := propagate (3,6,false) h979 u16 (by decide)
  have u18 := propagate (3,12,false) h1009 u17 (by decide)
  have u19 := propagate (3,11,true) h965 u18 (by decide)
  have u20 := propagate (3,5,false) h193 u19 (by decide)
  have u21 := propagate (3,7,false) h206 u20 (by decide)
  have u22 := propagate (3,10,false) h992 u21 (by decide)
  have u23 := propagate (3,13,false) h222 u22 (by decide)
  have u24 := propagate (4,7,false) h988 u23 (by decide)
  have u25 := propagate (4,13,false) h924 u24 (by decide)
  have u26 := propagate (13,6,false) h982 u25 (by decide)
  have u27 := propagate (13,4,true) h925 u26 (by decide)
  have u28 := propagate (13,11,false) h754 u27 (by decide)
  have u29 := propagate (13,12,false) h755 u28 (by decide)
  exact conflict h808 u29 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1011 (e : ℕ → ℕ)
    (h232 : Sat e c232)
    (h249 : Sat e c249)
    (h267 : Sat e c267)
    (h271 : Sat e c271)
    (h813 : Sat e c813)
    (h857 : Sat e c857)
    (h873 : Sat e c873)
    (h882 : Sat e c882)
    (h884 : Sat e c884)
    (h885 : Sat e c885)
    (h889 : Sat e c889)
    (h890 : Sat e c890)
    (h986 : Sat e c986)
    (h1007 : Sat e c1007)
    (h1010 : Sat e c1010)
    : Sat e c1011 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,11,true) h1010 u0 (by decide)
  have u2 := propagate (4,0,false) h232 u1 (by decide)
  have u3 := propagate (4,2,false) h249 u2 (by decide)
  have u4 := propagate (4,8,false) h267 u3 (by decide)
  have u5 := propagate (4,9,false) h271 u4 (by decide)
  have u6 := propagate (4,10,false) h1007 u5 (by decide)
  have u7 := propagate (4,12,false) h986 u6 (by decide)
  have u8 := propagate (6,1,false) h890 u7 (by decide)
  have u9 := propagate (6,3,false) h882 u8 (by decide)
  have u10 := propagate (6,4,false) h884 u9 (by decide)
  have u11 := propagate (6,13,false) h889 u10 (by decide)
  have u12 := propagate (9,4,false) h857 u11 (by decide)
  have u13 := propagate (9,11,false) h885 u12 (by decide)
  have u14 := propagate (9,13,false) h873 u13 (by decide)
  exact conflict h813 u14 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1012 (e : ℕ → ℕ)
    (h193 : Sat e c193)
    (h206 : Sat e c206)
    (h218 : Sat e c218)
    (h222 : Sat e c222)
    (h983 : Sat e c983)
    (h1011 : Sat e c1011)
    : Sat e c1012 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (3,5,false) h193 u0 (by decide)
  have u2 := propagate (3,7,false) h206 u1 (by decide)
  have u3 := propagate (3,10,false) h218 u2 (by decide)
  have u4 := propagate (3,13,false) h222 u3 (by decide)
  have u5 := propagate (9,7,false) h983 u4 (by decide)
  exact conflict h1011 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1013 (e : ℕ → ℕ)
    (h194 : Sat e c194)
    (h207 : Sat e c207)
    (h219 : Sat e c219)
    (h223 : Sat e c223)
    (h533 : Sat e c533)
    (h545 : Sat e c545)
    (h546 : Sat e c546)
    (h678 : Sat e c678)
    (h687 : Sat e c687)
    (h718 : Sat e c718)
    (h826 : Sat e c826)
    (h834 : Sat e c834)
    (h857 : Sat e c857)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h974 : Sat e c974)
    (h980 : Sat e c980)
    (h984 : Sat e c984)
    (h1002 : Sat e c1002)
    (h1011 : Sat e c1011)
    (h1012 : Sat e c1012)
    : Sat e c1013 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (9,7,true) h1011 u0 (by decide)
  have u2 := propagate (9,8,false) h545 u1 (by decide)
  have u3 := propagate (9,4,false) h857 u2 (by decide)
  have u4 := propagate (9,5,false) h533 u3 (by decide)
  have u5 := propagate (9,10,false) h546 u4 (by decide)
  have u6 := propagate (9,11,false) h885 u5 (by decide)
  have u7 := propagate (9,12,false) h875 u6 (by decide)
  have u8 := propagate (12,5,false) h826 u7 (by decide)
  have u9 := propagate (12,10,false) h834 u8 (by decide)
  have u10 := propagate (12,8,true) h1002 u9 (by decide)
  have u11 := propagate (12,1,false) h678 u10 (by decide)
  have u12 := propagate (12,2,false) h687 u11 (by decide)
  have u13 := propagate (12,9,false) h718 u12 (by decide)
  have u14 := propagate (3,6,false) h984 u13 (by decide)
  have u15 := propagate (3,11,false) h1012 u14 (by decide)
  have u16 := propagate (3,12,true) h974 u15 (by decide)
  have u17 := propagate (3,5,false) h194 u16 (by decide)
  have u18 := propagate (3,7,false) h207 u17 (by decide)
  have u19 := propagate (3,10,false) h219 u18 (by decide)
  have u20 := propagate (3,13,false) h223 u19 (by decide)
  exact conflict h980 u20 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1014 (e : ℕ → ℕ)
    (h241 : Sat e c241)
    (h262 : Sat e c262)
    (h274 : Sat e c274)
    (h278 : Sat e c278)
    (h982 : Sat e c982)
    (h1013 : Sat e c1013)
    : Sat e c1014 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,1,false) h241 u0 (by decide)
  have u2 := propagate (4,7,false) h262 u1 (by decide)
  have u3 := propagate (4,10,false) h274 u2 (by decide)
  have u4 := propagate (4,13,false) h278 u3 (by decide)
  have u5 := propagate (13,6,false) h982 u4 (by decide)
  exact conflict h1013 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1015 (e : ℕ → ℕ)
    (h225 : Sat e c225)
    (h228 : Sat e c228)
    (h231 : Sat e c231)
    (h234 : Sat e c234)
    (h982 : Sat e c982)
    (h1013 : Sat e c1013)
    : Sat e c1015 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,1,false) h225 u0 (by decide)
  have u2 := propagate (4,7,false) h228 u1 (by decide)
  have u3 := propagate (4,10,false) h231 u2 (by decide)
  have u4 := propagate (4,13,false) h234 u3 (by decide)
  have u5 := propagate (13,6,false) h982 u4 (by decide)
  exact conflict h1013 u5 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1016 (e : ℕ → ℕ)
    (h251 : Sat e c251)
    (h273 : Sat e c273)
    (h279 : Sat e c279)
    (h546 : Sat e c546)
    (h749 : Sat e c749)
    (h804 : Sat e c804)
    (h857 : Sat e c857)
    (h864 : Sat e c864)
    (h873 : Sat e c873)
    (h877 : Sat e c877)
    (h950 : Sat e c950)
    (h970 : Sat e c970)
    (h972 : Sat e c972)
    (h982 : Sat e c982)
    (h1007 : Sat e c1007)
    (h1011 : Sat e c1011)
    (h1013 : Sat e c1013)
    (h1014 : Sat e c1014)
    (h1015 : Sat e c1015)
    : Sat e c1016 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,0,false) h1015 u0 (by decide)
  have u2 := propagate (9,7,true) h1011 u1 (by decide)
  have u3 := propagate (9,10,false) h546 u2 (by decide)
  have u4 := propagate (4,1,false) h877 u3 (by decide)
  have u5 := propagate (4,10,false) h1007 u4 (by decide)
  have u6 := propagate (13,6,true) h1013 u5 (by decide)
  have u7 := propagate (4,13,true) h982 u6 (by decide)
  have u8 := propagate (4,2,false) h251 u7 (by decide)
  have u9 := propagate (13,2,false) h970 u8 (by decide)
  have u10 := propagate (13,4,false) h749 u9 (by decide)
  have u11 := propagate (13,8,false) h950 u10 (by decide)
  have u12 := propagate (13,9,false) h972 u11 (by decide)
  have u13 := propagate (4,8,false) h864 u12 (by decide)
  have u14 := propagate (4,9,false) h273 u13 (by decide)
  have u15 := propagate (4,11,false) h1014 u14 (by decide)
  have u16 := propagate (4,12,false) h279 u15 (by decide)
  have u17 := propagate (9,4,false) h857 u16 (by decide)
  have u18 := propagate (9,13,false) h873 u17 (by decide)
  exact conflict h804 u18 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem d1017 (e : ℕ → ℕ)
    (h237 : Sat e c237)
    (h252 : Sat e c252)
    (h259 : Sat e c259)
    (h263 : Sat e c263)
    (h533 : Sat e c533)
    (h545 : Sat e c545)
    (h546 : Sat e c546)
    (h687 : Sat e c687)
    (h718 : Sat e c718)
    (h826 : Sat e c826)
    (h834 : Sat e c834)
    (h857 : Sat e c857)
    (h875 : Sat e c875)
    (h885 : Sat e c885)
    (h954 : Sat e c954)
    (h977 : Sat e c977)
    (h1002 : Sat e c1002)
    (h1007 : Sat e c1007)
    (h1011 : Sat e c1011)
    (h1014 : Sat e c1014)
    (h1015 : Sat e c1015)
    (h1016 : Sat e c1016)
    : Sat e c1017 := by
  apply Classical.byContradiction
  intro hn
  have u0 := neg_sat hn
  have u1 := propagate (4,0,false) h1015 u0 (by decide)
  have u2 := propagate (4,7,true) h1016 u1 (by decide)
  have u3 := propagate (4,1,false) h237 u2 (by decide)
  have u4 := propagate (4,10,false) h1007 u3 (by decide)
  have u5 := propagate (4,11,false) h1014 u4 (by decide)
  have u6 := propagate (4,12,false) h263 u5 (by decide)
  have u7 := propagate (9,4,false) h857 u6 (by decide)
  have u8 := propagate (9,7,true) h1011 u7 (by decide)
  have u9 := propagate (9,5,false) h533 u8 (by decide)
  have u10 := propagate (9,10,false) h546 u9 (by decide)
  have u11 := propagate (9,11,false) h885 u10 (by decide)
  have u12 := propagate (9,12,false) h875 u11 (by decide)
  have u13 := propagate (12,5,false) h826 u12 (by decide)
  have u14 := propagate (12,10,false) h834 u13 (by decide)
  have u15 := propagate (12,8,true) h1002 u14 (by decide)
  have u16 := propagate (12,2,false) h687 u15 (by decide)
  have u17 := propagate (12,9,false) h718 u16 (by decide)
  have u18 := propagate (0,4,true) h954 u17 (by decide)
  have u19 := propagate (4,3,false) h252 u18 (by decide)
  have u20 := propagate (4,8,false) h259 u19 (by decide)
  have u21 := propagate (9,8,false) h545 u20 (by decide)
  exact conflict h977 u21 (by decide)

end PEqualNP.Outside.L_lib_30121

open PEqualNP.Outside.L_lib_30121

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000000 in
theorem PEqualNP.Outside.L_lib_30121 : (
  let N : List (List ℕ) := [[3, 8], [4, 10], [1, 9], [1, 4], [5, 6], [6, 7], [7, 11], [0, 13], [2, 3], [1, 3], [4, 5], [7, 12], [0, 7], [0, 3]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  change ∀ M : List (List ℕ), M.length = 14 →
    GraphOK M → Walks M
  intro M hlen hM
  obtain ⟨e,he⟩ := choose_extra hM
  apply Classical.byContradiction
  intro hno

  have h1 : Sat e c1 := pair_sat e 0 1 2 (by decide)
  have h2 : Sat e c2 := pair_sat e 0 1 4 (by decide)
  have h6 : Sat e c6 := pair_sat e 0 1 9 (by decide)
  have h11 : Sat e c11 := pair_sat e 0 2 4 (by decide)
  have h13 : Sat e c13 := pair_sat e 0 2 6 (by decide)
  have h17 : Sat e c17 := pair_sat e 0 2 11 (by decide)
  have h18 : Sat e c18 := pair_sat e 0 2 12 (by decide)
  have h19 : Sat e c19 := pair_sat e 0 2 13 (by decide)
  have h20 : Sat e c20 := pair_sat e 0 4 5 (by decide)
  have h21 : Sat e c21 := pair_sat e 0 4 6 (by decide)
  have h22 : Sat e c22 := pair_sat e 0 4 7 (by decide)
  have h23 : Sat e c23 := pair_sat e 0 4 9 (by decide)
  have h24 : Sat e c24 := pair_sat e 0 4 10 (by decide)
  have h25 : Sat e c25 := pair_sat e 0 4 11 (by decide)
  have h26 : Sat e c26 := pair_sat e 0 4 12 (by decide)
  have h27 : Sat e c27 := pair_sat e 0 4 13 (by decide)
  have h28 : Sat e c28 := pair_sat e 0 5 6 (by decide)
  have h32 : Sat e c32 := pair_sat e 0 5 11 (by decide)
  have h33 : Sat e c33 := pair_sat e 0 5 12 (by decide)
  have h35 : Sat e c35 := pair_sat e 0 6 7 (by decide)
  have h36 : Sat e c36 := pair_sat e 0 6 9 (by decide)
  have h37 : Sat e c37 := pair_sat e 0 6 10 (by decide)
  have h40 : Sat e c40 := pair_sat e 0 6 13 (by decide)
  have h43 : Sat e c43 := pair_sat e 0 7 11 (by decide)
  have h44 : Sat e c44 := pair_sat e 0 7 12 (by decide)
  have h47 : Sat e c47 := pair_sat e 0 9 11 (by decide)
  have h48 : Sat e c48 := pair_sat e 0 9 12 (by decide)
  have h49 : Sat e c49 := pair_sat e 0 9 13 (by decide)
  have h50 : Sat e c50 := pair_sat e 0 10 11 (by decide)
  have h51 : Sat e c51 := pair_sat e 0 10 12 (by decide)
  have h54 : Sat e c54 := pair_sat e 0 11 13 (by decide)
  have h55 : Sat e c55 := pair_sat e 0 12 13 (by decide)
  have h113 : Sat e c113 := pair_sat e 2 0 3 (by decide)
  have h115 : Sat e c115 := pair_sat e 2 0 5 (by decide)
  have h117 : Sat e c117 := pair_sat e 2 0 7 (by decide)
  have h119 : Sat e c119 := pair_sat e 2 0 10 (by decide)
  have h122 : Sat e c122 := pair_sat e 2 0 13 (by decide)
  have h123 : Sat e c123 := pair_sat e 2 3 4 (by decide)
  have h124 : Sat e c124 := pair_sat e 2 3 5 (by decide)
  have h125 : Sat e c125 := pair_sat e 2 3 6 (by decide)
  have h127 : Sat e c127 := pair_sat e 2 3 8 (by decide)
  have h128 : Sat e c128 := pair_sat e 2 3 10 (by decide)
  have h129 : Sat e c129 := pair_sat e 2 3 11 (by decide)
  have h130 : Sat e c130 := pair_sat e 2 3 12 (by decide)
  have h132 : Sat e c132 := pair_sat e 2 4 5 (by decide)
  have h134 : Sat e c134 := pair_sat e 2 4 7 (by decide)
  have h136 : Sat e c136 := pair_sat e 2 4 10 (by decide)
  have h139 : Sat e c139 := pair_sat e 2 4 13 (by decide)
  have h140 : Sat e c140 := pair_sat e 2 5 6 (by decide)
  have h141 : Sat e c141 := pair_sat e 2 5 7 (by decide)
  have h142 : Sat e c142 := pair_sat e 2 5 8 (by decide)
  have h144 : Sat e c144 := pair_sat e 2 5 11 (by decide)
  have h145 : Sat e c145 := pair_sat e 2 5 12 (by decide)
  have h146 : Sat e c146 := pair_sat e 2 5 13 (by decide)
  have h147 : Sat e c147 := pair_sat e 2 6 7 (by decide)
  have h149 : Sat e c149 := pair_sat e 2 6 10 (by decide)
  have h152 : Sat e c152 := pair_sat e 2 6 13 (by decide)
  have h153 : Sat e c153 := pair_sat e 2 7 8 (by decide)
  have h154 : Sat e c154 := pair_sat e 2 7 10 (by decide)
  have h155 : Sat e c155 := pair_sat e 2 7 11 (by decide)
  have h156 : Sat e c156 := pair_sat e 2 7 12 (by decide)
  have h158 : Sat e c158 := pair_sat e 2 8 10 (by decide)
  have h161 : Sat e c161 := pair_sat e 2 8 13 (by decide)
  have h162 : Sat e c162 := pair_sat e 2 10 11 (by decide)
  have h163 : Sat e c163 := pair_sat e 2 10 12 (by decide)
  have h164 : Sat e c164 := pair_sat e 2 10 13 (by decide)
  have h166 : Sat e c166 := pair_sat e 2 11 13 (by decide)
  have h167 : Sat e c167 := pair_sat e 2 12 13 (by decide)
  have h170 : Sat e c170 := pair_sat e 3 0 5 (by decide)
  have h171 : Sat e c171 := pair_sat e 3 0 6 (by decide)
  have h172 : Sat e c172 := pair_sat e 3 0 7 (by decide)
  have h175 : Sat e c175 := pair_sat e 3 0 10 (by decide)
  have h176 : Sat e c176 := pair_sat e 3 0 11 (by decide)
  have h177 : Sat e c177 := pair_sat e 3 0 12 (by decide)
  have h178 : Sat e c178 := pair_sat e 3 0 13 (by decide)
  have h188 : Sat e c188 := pair_sat e 3 5 6 (by decide)
  have h190 : Sat e c190 := pair_sat e 3 5 8 (by decide)
  have h191 : Sat e c191 := pair_sat e 3 5 9 (by decide)
  have h192 : Sat e c192 := pair_sat e 3 5 10 (by decide)
  have h193 : Sat e c193 := pair_sat e 3 5 11 (by decide)
  have h194 : Sat e c194 := pair_sat e 3 5 12 (by decide)
  have h196 : Sat e c196 := pair_sat e 3 6 7 (by decide)
  have h197 : Sat e c197 := pair_sat e 3 6 8 (by decide)
  have h199 : Sat e c199 := pair_sat e 3 6 10 (by decide)
  have h202 : Sat e c202 := pair_sat e 3 6 13 (by decide)
  have h203 : Sat e c203 := pair_sat e 3 7 8 (by decide)
  have h204 : Sat e c204 := pair_sat e 3 7 9 (by decide)
  have h205 : Sat e c205 := pair_sat e 3 7 10 (by decide)
  have h206 : Sat e c206 := pair_sat e 3 7 11 (by decide)
  have h207 : Sat e c207 := pair_sat e 3 7 12 (by decide)
  have h210 : Sat e c210 := pair_sat e 3 8 10 (by decide)
  have h211 : Sat e c211 := pair_sat e 3 8 11 (by decide)
  have h212 : Sat e c212 := pair_sat e 3 8 12 (by decide)
  have h213 : Sat e c213 := pair_sat e 3 8 13 (by decide)
  have h214 : Sat e c214 := pair_sat e 3 9 10 (by decide)
  have h217 : Sat e c217 := pair_sat e 3 9 13 (by decide)
  have h218 : Sat e c218 := pair_sat e 3 10 11 (by decide)
  have h219 : Sat e c219 := pair_sat e 3 10 12 (by decide)
  have h220 : Sat e c220 := pair_sat e 3 10 13 (by decide)
  have h222 : Sat e c222 := pair_sat e 3 11 13 (by decide)
  have h223 : Sat e c223 := pair_sat e 3 12 13 (by decide)
  have h225 : Sat e c225 := pair_sat e 4 0 1 (by decide)
  have h228 : Sat e c228 := pair_sat e 4 0 7 (by decide)
  have h231 : Sat e c231 := pair_sat e 4 0 10 (by decide)
  have h232 : Sat e c232 := pair_sat e 4 0 11 (by decide)
  have h233 : Sat e c233 := pair_sat e 4 0 12 (by decide)
  have h234 : Sat e c234 := pair_sat e 4 0 13 (by decide)
  have h235 : Sat e c235 := pair_sat e 4 1 2 (by decide)
  have h236 : Sat e c236 := pair_sat e 4 1 3 (by decide)
  have h237 : Sat e c237 := pair_sat e 4 1 7 (by decide)
  have h238 : Sat e c238 := pair_sat e 4 1 8 (by decide)
  have h239 : Sat e c239 := pair_sat e 4 1 9 (by decide)
  have h240 : Sat e c240 := pair_sat e 4 1 10 (by decide)
  have h241 : Sat e c241 := pair_sat e 4 1 11 (by decide)
  have h242 : Sat e c242 := pair_sat e 4 1 12 (by decide)
  have h243 : Sat e c243 := pair_sat e 4 1 13 (by decide)
  have h245 : Sat e c245 := pair_sat e 4 2 7 (by decide)
  have h248 : Sat e c248 := pair_sat e 4 2 10 (by decide)
  have h249 : Sat e c249 := pair_sat e 4 2 11 (by decide)
  have h250 : Sat e c250 := pair_sat e 4 2 12 (by decide)
  have h251 : Sat e c251 := pair_sat e 4 2 13 (by decide)
  have h252 : Sat e c252 := pair_sat e 4 3 7 (by decide)
  have h255 : Sat e c255 := pair_sat e 4 3 10 (by decide)
  have h256 : Sat e c256 := pair_sat e 4 3 11 (by decide)
  have h257 : Sat e c257 := pair_sat e 4 3 12 (by decide)
  have h258 : Sat e c258 := pair_sat e 4 3 13 (by decide)
  have h259 : Sat e c259 := pair_sat e 4 7 8 (by decide)
  have h260 : Sat e c260 := pair_sat e 4 7 9 (by decide)
  have h261 : Sat e c261 := pair_sat e 4 7 10 (by decide)
  have h262 : Sat e c262 := pair_sat e 4 7 11 (by decide)
  have h263 : Sat e c263 := pair_sat e 4 7 12 (by decide)
  have h264 : Sat e c264 := pair_sat e 4 7 13 (by decide)
  have h266 : Sat e c266 := pair_sat e 4 8 10 (by decide)
  have h267 : Sat e c267 := pair_sat e 4 8 11 (by decide)
  have h268 : Sat e c268 := pair_sat e 4 8 12 (by decide)
  have h269 : Sat e c269 := pair_sat e 4 8 13 (by decide)
  have h270 : Sat e c270 := pair_sat e 4 9 10 (by decide)
  have h271 : Sat e c271 := pair_sat e 4 9 11 (by decide)
  have h272 : Sat e c272 := pair_sat e 4 9 12 (by decide)
  have h273 : Sat e c273 := pair_sat e 4 9 13 (by decide)
  have h274 : Sat e c274 := pair_sat e 4 10 11 (by decide)
  have h275 : Sat e c275 := pair_sat e 4 10 12 (by decide)
  have h276 : Sat e c276 := pair_sat e 4 10 13 (by decide)
  have h277 : Sat e c277 := pair_sat e 4 11 12 (by decide)
  have h278 : Sat e c278 := pair_sat e 4 11 13 (by decide)
  have h279 : Sat e c279 := pair_sat e 4 12 13 (by decide)
  have h281 : Sat e c281 := pair_sat e 5 0 1 (by decide)
  have h284 : Sat e c284 := pair_sat e 5 0 4 (by decide)
  have h291 : Sat e c291 := pair_sat e 5 1 2 (by decide)
  have h292 : Sat e c292 := pair_sat e 5 1 3 (by decide)
  have h294 : Sat e c294 := pair_sat e 5 1 8 (by decide)
  have h295 : Sat e c295 := pair_sat e 5 1 9 (by decide)
  have h296 : Sat e c296 := pair_sat e 5 1 10 (by decide)
  have h297 : Sat e c297 := pair_sat e 5 1 11 (by decide)
  have h298 : Sat e c298 := pair_sat e 5 1 12 (by decide)
  have h299 : Sat e c299 := pair_sat e 5 1 13 (by decide)
  have h301 : Sat e c301 := pair_sat e 5 2 4 (by decide)
  have h308 : Sat e c308 := pair_sat e 5 3 4 (by decide)
  have h312 : Sat e c312 := pair_sat e 5 3 11 (by decide)
  have h313 : Sat e c313 := pair_sat e 5 3 12 (by decide)
  have h314 : Sat e c314 := pair_sat e 5 3 13 (by decide)
  have h315 : Sat e c315 := pair_sat e 5 4 8 (by decide)
  have h316 : Sat e c316 := pair_sat e 5 4 9 (by decide)
  have h317 : Sat e c317 := pair_sat e 5 4 10 (by decide)
  have h318 : Sat e c318 := pair_sat e 5 4 11 (by decide)
  have h319 : Sat e c319 := pair_sat e 5 4 12 (by decide)
  have h320 : Sat e c320 := pair_sat e 5 4 13 (by decide)
  have h334 : Sat e c334 := pair_sat e 5 11 13 (by decide)
  have h335 : Sat e c335 := pair_sat e 5 12 13 (by decide)
  have h337 : Sat e c337 := pair_sat e 6 0 1 (by decide)
  have h339 : Sat e c339 := pair_sat e 6 0 3 (by decide)
  have h340 : Sat e c340 := pair_sat e 6 0 4 (by decide)
  have h341 : Sat e c341 := pair_sat e 6 0 5 (by decide)
  have h344 : Sat e c344 := pair_sat e 6 0 10 (by decide)
  have h346 : Sat e c346 := pair_sat e 6 0 13 (by decide)
  have h347 : Sat e c347 := pair_sat e 6 1 2 (by decide)
  have h350 : Sat e c350 := pair_sat e 6 1 5 (by decide)
  have h351 : Sat e c351 := pair_sat e 6 1 8 (by decide)
  have h352 : Sat e c352 := pair_sat e 6 1 9 (by decide)
  have h353 : Sat e c353 := pair_sat e 6 1 10 (by decide)
  have h354 : Sat e c354 := pair_sat e 6 1 12 (by decide)
  have h356 : Sat e c356 := pair_sat e 6 2 3 (by decide)
  have h357 : Sat e c357 := pair_sat e 6 2 4 (by decide)
  have h358 : Sat e c358 := pair_sat e 6 2 5 (by decide)
  have h361 : Sat e c361 := pair_sat e 6 2 10 (by decide)
  have h363 : Sat e c363 := pair_sat e 6 2 13 (by decide)
  have h365 : Sat e c365 := pair_sat e 6 3 5 (by decide)
  have h366 : Sat e c366 := pair_sat e 6 3 8 (by decide)
  have h367 : Sat e c367 := pair_sat e 6 3 9 (by decide)
  have h368 : Sat e c368 := pair_sat e 6 3 10 (by decide)
  have h369 : Sat e c369 := pair_sat e 6 3 12 (by decide)
  have h371 : Sat e c371 := pair_sat e 6 4 5 (by decide)
  have h372 : Sat e c372 := pair_sat e 6 4 8 (by decide)
  have h373 : Sat e c373 := pair_sat e 6 4 9 (by decide)
  have h374 : Sat e c374 := pair_sat e 6 4 10 (by decide)
  have h375 : Sat e c375 := pair_sat e 6 4 12 (by decide)
  have h377 : Sat e c377 := pair_sat e 6 5 8 (by decide)
  have h378 : Sat e c378 := pair_sat e 6 5 9 (by decide)
  have h380 : Sat e c380 := pair_sat e 6 5 12 (by decide)
  have h381 : Sat e c381 := pair_sat e 6 5 13 (by decide)
  have h383 : Sat e c383 := pair_sat e 6 8 10 (by decide)
  have h385 : Sat e c385 := pair_sat e 6 8 13 (by decide)
  have h386 : Sat e c386 := pair_sat e 6 9 10 (by decide)
  have h388 : Sat e c388 := pair_sat e 6 9 13 (by decide)
  have h389 : Sat e c389 := pair_sat e 6 10 12 (by decide)
  have h390 : Sat e c390 := pair_sat e 6 10 13 (by decide)
  have h391 : Sat e c391 := pair_sat e 6 12 13 (by decide)
  have h393 : Sat e c393 := pair_sat e 7 1 2 (by decide)
  have h396 : Sat e c396 := pair_sat e 7 1 5 (by decide)
  have h398 : Sat e c398 := pair_sat e 7 1 8 (by decide)
  have h399 : Sat e c399 := pair_sat e 7 1 9 (by decide)
  have h400 : Sat e c400 := pair_sat e 7 1 10 (by decide)
  have h403 : Sat e c403 := pair_sat e 7 2 3 (by decide)
  have h404 : Sat e c404 := pair_sat e 7 2 4 (by decide)
  have h406 : Sat e c406 := pair_sat e 7 2 6 (by decide)
  have h410 : Sat e c410 := pair_sat e 7 2 11 (by decide)
  have h411 : Sat e c411 := pair_sat e 7 2 12 (by decide)
  have h413 : Sat e c413 := pair_sat e 7 3 5 (by decide)
  have h415 : Sat e c415 := pair_sat e 7 3 8 (by decide)
  have h416 : Sat e c416 := pair_sat e 7 3 9 (by decide)
  have h417 : Sat e c417 := pair_sat e 7 3 10 (by decide)
  have h420 : Sat e c420 := pair_sat e 7 4 5 (by decide)
  have h422 : Sat e c422 := pair_sat e 7 4 8 (by decide)
  have h423 : Sat e c423 := pair_sat e 7 4 9 (by decide)
  have h424 : Sat e c424 := pair_sat e 7 4 10 (by decide)
  have h427 : Sat e c427 := pair_sat e 7 5 6 (by decide)
  have h431 : Sat e c431 := pair_sat e 7 5 11 (by decide)
  have h432 : Sat e c432 := pair_sat e 7 5 12 (by decide)
  have h433 : Sat e c433 := pair_sat e 7 6 8 (by decide)
  have h434 : Sat e c434 := pair_sat e 7 6 9 (by decide)
  have h435 : Sat e c435 := pair_sat e 7 6 10 (by decide)
  have h440 : Sat e c440 := pair_sat e 7 8 11 (by decide)
  have h441 : Sat e c441 := pair_sat e 7 8 12 (by decide)
  have h443 : Sat e c443 := pair_sat e 7 9 11 (by decide)
  have h444 : Sat e c444 := pair_sat e 7 9 12 (by decide)
  have h445 : Sat e c445 := pair_sat e 7 10 11 (by decide)
  have h446 : Sat e c446 := pair_sat e 7 10 12 (by decide)
  have h468 : Sat e c468 := pair_sat e 8 4 5 (by decide)
  have h469 : Sat e c469 := pair_sat e 8 4 6 (by decide)
  have h470 : Sat e c470 := pair_sat e 8 4 7 (by decide)
  have h471 : Sat e c471 := pair_sat e 8 4 9 (by decide)
  have h472 : Sat e c472 := pair_sat e 8 4 10 (by decide)
  have h473 : Sat e c473 := pair_sat e 8 4 11 (by decide)
  have h474 : Sat e c474 := pair_sat e 8 4 12 (by decide)
  have h475 : Sat e c475 := pair_sat e 8 4 13 (by decide)
  have h476 : Sat e c476 := pair_sat e 8 5 6 (by decide)
  have h478 : Sat e c478 := pair_sat e 8 5 9 (by decide)
  have h480 : Sat e c480 := pair_sat e 8 5 11 (by decide)
  have h481 : Sat e c481 := pair_sat e 8 5 12 (by decide)
  have h483 : Sat e c483 := pair_sat e 8 6 7 (by decide)
  have h485 : Sat e c485 := pair_sat e 8 6 10 (by decide)
  have h488 : Sat e c488 := pair_sat e 8 6 13 (by decide)
  have h489 : Sat e c489 := pair_sat e 8 7 9 (by decide)
  have h491 : Sat e c491 := pair_sat e 8 7 11 (by decide)
  have h492 : Sat e c492 := pair_sat e 8 7 12 (by decide)
  have h494 : Sat e c494 := pair_sat e 8 9 10 (by decide)
  have h497 : Sat e c497 := pair_sat e 8 9 13 (by decide)
  have h498 : Sat e c498 := pair_sat e 8 10 11 (by decide)
  have h499 : Sat e c499 := pair_sat e 8 10 12 (by decide)
  have h502 : Sat e c502 := pair_sat e 8 11 13 (by decide)
  have h503 : Sat e c503 := pair_sat e 8 12 13 (by decide)
  have h507 : Sat e c507 := pair_sat e 9 0 5 (by decide)
  have h509 : Sat e c509 := pair_sat e 9 0 7 (by decide)
  have h511 : Sat e c511 := pair_sat e 9 0 10 (by decide)
  have h514 : Sat e c514 := pair_sat e 9 0 13 (by decide)
  have h524 : Sat e c524 := pair_sat e 9 4 5 (by decide)
  have h526 : Sat e c526 := pair_sat e 9 4 7 (by decide)
  have h528 : Sat e c528 := pair_sat e 9 4 10 (by decide)
  have h531 : Sat e c531 := pair_sat e 9 4 13 (by decide)
  have h532 : Sat e c532 := pair_sat e 9 5 6 (by decide)
  have h533 : Sat e c533 := pair_sat e 9 5 7 (by decide)
  have h534 : Sat e c534 := pair_sat e 9 5 8 (by decide)
  have h536 : Sat e c536 := pair_sat e 9 5 11 (by decide)
  have h537 : Sat e c537 := pair_sat e 9 5 12 (by decide)
  have h538 : Sat e c538 := pair_sat e 9 5 13 (by decide)
  have h539 : Sat e c539 := pair_sat e 9 6 7 (by decide)
  have h541 : Sat e c541 := pair_sat e 9 6 10 (by decide)
  have h544 : Sat e c544 := pair_sat e 9 6 13 (by decide)
  have h545 : Sat e c545 := pair_sat e 9 7 8 (by decide)
  have h546 : Sat e c546 := pair_sat e 9 7 10 (by decide)
  have h547 : Sat e c547 := pair_sat e 9 7 11 (by decide)
  have h548 : Sat e c548 := pair_sat e 9 7 12 (by decide)
  have h549 : Sat e c549 := pair_sat e 9 7 13 (by decide)
  have h550 : Sat e c550 := pair_sat e 9 8 10 (by decide)
  have h553 : Sat e c553 := pair_sat e 9 8 13 (by decide)
  have h554 : Sat e c554 := pair_sat e 9 10 11 (by decide)
  have h555 : Sat e c555 := pair_sat e 9 10 12 (by decide)
  have h556 : Sat e c556 := pair_sat e 9 10 13 (by decide)
  have h558 : Sat e c558 := pair_sat e 9 11 13 (by decide)
  have h559 : Sat e c559 := pair_sat e 9 12 13 (by decide)
  have h561 : Sat e c561 := pair_sat e 10 0 1 (by decide)
  have h571 : Sat e c571 := pair_sat e 10 1 2 (by decide)
  have h572 : Sat e c572 := pair_sat e 10 1 3 (by decide)
  have h573 : Sat e c573 := pair_sat e 10 1 6 (by decide)
  have h574 : Sat e c574 := pair_sat e 10 1 7 (by decide)
  have h575 : Sat e c575 := pair_sat e 10 1 8 (by decide)
  have h576 : Sat e c576 := pair_sat e 10 1 9 (by decide)
  have h577 : Sat e c577 := pair_sat e 10 1 11 (by decide)
  have h578 : Sat e c578 := pair_sat e 10 1 12 (by decide)
  have h579 : Sat e c579 := pair_sat e 10 1 13 (by decide)
  have h617 : Sat e c617 := pair_sat e 11 0 1 (by decide)
  have h619 : Sat e c619 := pair_sat e 11 0 3 (by decide)
  have h620 : Sat e c620 := pair_sat e 11 0 4 (by decide)
  have h621 : Sat e c621 := pair_sat e 11 0 5 (by decide)
  have h625 : Sat e c625 := pair_sat e 11 0 10 (by decide)
  have h626 : Sat e c626 := pair_sat e 11 0 13 (by decide)
  have h627 : Sat e c627 := pair_sat e 11 1 2 (by decide)
  have h630 : Sat e c630 := pair_sat e 11 1 5 (by decide)
  have h632 : Sat e c632 := pair_sat e 11 1 8 (by decide)
  have h633 : Sat e c633 := pair_sat e 11 1 9 (by decide)
  have h634 : Sat e c634 := pair_sat e 11 1 10 (by decide)
  have h636 : Sat e c636 := pair_sat e 11 2 3 (by decide)
  have h637 : Sat e c637 := pair_sat e 11 2 4 (by decide)
  have h638 : Sat e c638 := pair_sat e 11 2 5 (by decide)
  have h642 : Sat e c642 := pair_sat e 11 2 10 (by decide)
  have h643 : Sat e c643 := pair_sat e 11 2 13 (by decide)
  have h645 : Sat e c645 := pair_sat e 11 3 5 (by decide)
  have h647 : Sat e c647 := pair_sat e 11 3 8 (by decide)
  have h648 : Sat e c648 := pair_sat e 11 3 9 (by decide)
  have h649 : Sat e c649 := pair_sat e 11 3 10 (by decide)
  have h651 : Sat e c651 := pair_sat e 11 4 5 (by decide)
  have h653 : Sat e c653 := pair_sat e 11 4 8 (by decide)
  have h654 : Sat e c654 := pair_sat e 11 4 9 (by decide)
  have h655 : Sat e c655 := pair_sat e 11 4 10 (by decide)
  have h658 : Sat e c658 := pair_sat e 11 5 8 (by decide)
  have h659 : Sat e c659 := pair_sat e 11 5 9 (by decide)
  have h661 : Sat e c661 := pair_sat e 11 5 13 (by decide)
  have h667 : Sat e c667 := pair_sat e 11 8 10 (by decide)
  have h668 : Sat e c668 := pair_sat e 11 8 13 (by decide)
  have h669 : Sat e c669 := pair_sat e 11 9 10 (by decide)
  have h670 : Sat e c670 := pair_sat e 11 9 13 (by decide)
  have h671 : Sat e c671 := pair_sat e 11 10 13 (by decide)
  have h673 : Sat e c673 := pair_sat e 12 1 2 (by decide)
  have h678 : Sat e c678 := pair_sat e 12 1 8 (by decide)
  have h679 : Sat e c679 := pair_sat e 12 1 9 (by decide)
  have h682 : Sat e c682 := pair_sat e 12 1 13 (by decide)
  have h683 : Sat e c683 := pair_sat e 12 2 3 (by decide)
  have h684 : Sat e c684 := pair_sat e 12 2 4 (by decide)
  have h685 : Sat e c685 := pair_sat e 12 2 5 (by decide)
  have h687 : Sat e c687 := pair_sat e 12 2 8 (by decide)
  have h688 : Sat e c688 := pair_sat e 12 2 9 (by decide)
  have h689 : Sat e c689 := pair_sat e 12 2 10 (by decide)
  have h691 : Sat e c691 := pair_sat e 12 2 13 (by decide)
  have h693 : Sat e c693 := pair_sat e 12 3 5 (by decide)
  have h695 : Sat e c695 := pair_sat e 12 3 8 (by decide)
  have h696 : Sat e c696 := pair_sat e 12 3 9 (by decide)
  have h697 : Sat e c697 := pair_sat e 12 3 10 (by decide)
  have h699 : Sat e c699 := pair_sat e 12 3 13 (by decide)
  have h700 : Sat e c700 := pair_sat e 12 4 5 (by decide)
  have h702 : Sat e c702 := pair_sat e 12 4 8 (by decide)
  have h703 : Sat e c703 := pair_sat e 12 4 9 (by decide)
  have h704 : Sat e c704 := pair_sat e 12 4 10 (by decide)
  have h708 : Sat e c708 := pair_sat e 12 5 8 (by decide)
  have h709 : Sat e c709 := pair_sat e 12 5 9 (by decide)
  have h712 : Sat e c712 := pair_sat e 12 5 13 (by decide)
  have h718 : Sat e c718 := pair_sat e 12 8 9 (by decide)
  have h719 : Sat e c719 := pair_sat e 12 8 10 (by decide)
  have h721 : Sat e c721 := pair_sat e 12 8 13 (by decide)
  have h722 : Sat e c722 := pair_sat e 12 9 10 (by decide)
  have h724 : Sat e c724 := pair_sat e 12 9 13 (by decide)
  have h726 : Sat e c726 := pair_sat e 12 10 13 (by decide)
  have h729 : Sat e c729 := pair_sat e 13 1 2 (by decide)
  have h730 : Sat e c730 := pair_sat e 13 1 4 (by decide)
  have h732 : Sat e c732 := pair_sat e 13 1 6 (by decide)
  have h734 : Sat e c734 := pair_sat e 13 1 8 (by decide)
  have h735 : Sat e c735 := pair_sat e 13 1 9 (by decide)
  have h737 : Sat e c737 := pair_sat e 13 1 11 (by decide)
  have h738 : Sat e c738 := pair_sat e 13 1 12 (by decide)
  have h739 : Sat e c739 := pair_sat e 13 2 4 (by decide)
  have h740 : Sat e c740 := pair_sat e 13 2 5 (by decide)
  have h741 : Sat e c741 := pair_sat e 13 2 6 (by decide)
  have h742 : Sat e c742 := pair_sat e 13 2 7 (by decide)
  have h745 : Sat e c745 := pair_sat e 13 2 10 (by decide)
  have h746 : Sat e c746 := pair_sat e 13 2 11 (by decide)
  have h747 : Sat e c747 := pair_sat e 13 2 12 (by decide)
  have h748 : Sat e c748 := pair_sat e 13 4 5 (by decide)
  have h749 : Sat e c749 := pair_sat e 13 4 6 (by decide)
  have h750 : Sat e c750 := pair_sat e 13 4 7 (by decide)
  have h751 : Sat e c751 := pair_sat e 13 4 8 (by decide)
  have h752 : Sat e c752 := pair_sat e 13 4 9 (by decide)
  have h753 : Sat e c753 := pair_sat e 13 4 10 (by decide)
  have h754 : Sat e c754 := pair_sat e 13 4 11 (by decide)
  have h755 : Sat e c755 := pair_sat e 13 4 12 (by decide)
  have h756 : Sat e c756 := pair_sat e 13 5 6 (by decide)
  have h758 : Sat e c758 := pair_sat e 13 5 8 (by decide)
  have h759 : Sat e c759 := pair_sat e 13 5 9 (by decide)
  have h761 : Sat e c761 := pair_sat e 13 5 11 (by decide)
  have h762 : Sat e c762 := pair_sat e 13 5 12 (by decide)
  have h763 : Sat e c763 := pair_sat e 13 6 7 (by decide)
  have h764 : Sat e c764 := pair_sat e 13 6 8 (by decide)
  have h765 : Sat e c765 := pair_sat e 13 6 9 (by decide)
  have h766 : Sat e c766 := pair_sat e 13 6 10 (by decide)
  have h767 : Sat e c767 := pair_sat e 13 6 11 (by decide)
  have h768 : Sat e c768 := pair_sat e 13 6 12 (by decide)
  have h769 : Sat e c769 := pair_sat e 13 7 8 (by decide)
  have h770 : Sat e c770 := pair_sat e 13 7 9 (by decide)
  have h772 : Sat e c772 := pair_sat e 13 7 11 (by decide)
  have h773 : Sat e c773 := pair_sat e 13 7 12 (by decide)
  have h775 : Sat e c775 := pair_sat e 13 8 10 (by decide)
  have h776 : Sat e c776 := pair_sat e 13 8 11 (by decide)
  have h777 : Sat e c777 := pair_sat e 13 8 12 (by decide)
  have h778 : Sat e c778 := pair_sat e 13 9 10 (by decide)
  have h779 : Sat e c779 := pair_sat e 13 9 11 (by decide)
  have h780 : Sat e c780 := pair_sat e 13 9 12 (by decide)
  have h781 : Sat e c781 := pair_sat e 13 10 11 (by decide)
  have h782 : Sat e c782 := pair_sat e 13 10 12 (by decide)
  have h783 : Sat e c783 := pair_sat e 13 11 12 (by decide)
  have h784 : Sat e c784 := mask_sat hM he hno 50 (by decide) (by decide)
  have h785 : Sat e c785 := mask_sat hM he hno 403 (by decide) (by decide)
  have h786 : Sat e c786 := mask_sat hM he hno 1026 (by decide) (by decide)
  have h787 : Sat e c787 := mask_sat hM he hno 1042 (by decide) (by decide)
  have h788 : Sat e c788 := mask_sat hM he hno 1122 (by decide) (by decide)
  have h789 : Sat e c789 := mask_sat hM he hno 1195 (by decide) (by decide)
  have h790 : Sat e c790 := mask_sat hM he hno 3194 (by decide) (by decide)
  have h791 : Sat e c791 := mask_sat hM he hno 6227 (by decide) (by decide)
  have h792 : Sat e c792 := mask_sat hM he hno 6235 (by decide) (by decide)
  have h793 : Sat e c793 := mask_sat hM he hno 6362 (by decide) (by decide)
  have h794 : Sat e c794 := mask_sat hM he hno 6746 (by decide) (by decide)
  have h795 : Sat e c795 := mask_sat hM he hno 6995 (by decide) (by decide)
  have h796 : Sat e c796 := mask_sat hM he hno 7266 (by decide) (by decide)
  have h797 : Sat e c797 := mask_sat hM he hno 7267 (by decide) (by decide)
  have h798 : Sat e c798 := mask_sat hM he hno 7290 (by decide) (by decide)
  have h799 : Sat e c799 := mask_sat hM he hno 7530 (by decide) (by decide)
  have h800 : Sat e c800 := mask_sat hM he hno 8035 (by decide) (by decide)
  have h801 : Sat e c801 := mask_sat hM he hno 8282 (by decide) (by decide)
  have h802 : Sat e c802 := mask_sat hM he hno 8410 (by decide) (by decide)
  have h803 : Sat e c803 := mask_sat hM he hno 9115 (by decide) (by decide)
  have h804 : Sat e c804 := mask_sat hM he hno 9242 (by decide) (by decide)
  have h805 : Sat e c805 := mask_sat hM he hno 9378 (by decide) (by decide)
  have h806 : Sat e c806 := mask_sat hM he hno 9379 (by decide) (by decide)
  have h807 : Sat e c807 := mask_sat hM he hno 9386 (by decide) (by decide)
  have h808 : Sat e c808 := mask_sat hM he hno 9394 (by decide) (by decide)
  have h809 : Sat e c809 := mask_sat hM he hno 9442 (by decide) (by decide)
  have h810 : Sat e c810 := mask_sat hM he hno 9635 (by decide) (by decide)
  have h811 : Sat e c811 := mask_sat hM he hno 9898 (by decide) (by decide)
  have h812 : Sat e c812 := mask_sat hM he hno 10330 (by decide) (by decide)
  have h813 : Sat e c813 := mask_sat hM he hno 10394 (by decide) (by decide)
  have h814 : Sat e c814 := mask_sat hM he hno 11426 (by decide) (by decide)
  have h815 : Sat e c815 := mask_sat hM he hno 12442 (by decide) (by decide)
  have h816 : Sat e c816 := mask_sat hM he hno 13474 (by decide) (by decide)
  have h817 : Sat e c817 := mask_sat hM he hno 14426 (by decide) (by decide)
  have h818 : Sat e c818 := mask_sat hM he hno 14427 (by decide) (by decide)
  have h819 : Sat e c819 := mask_sat hM he hno 14546 (by decide) (by decide)
  have h820 : Sat e c820 := mask_sat hM he hno 14682 (by decide) (by decide)
  have h821 : Sat e c821 := mask_sat hM he hno 15586 (by decide) (by decide)
  have h822 : Sat e c822 := mask_sat hM he hno 15602 (by decide) (by decide)
  have h824 : Sat e c824 := d824 e h532 h539 h541 h544 h807
  have h825 : Sat e c825 := d825 e h514 h673 h683 h685 h789 h807
  have h826 : Sat e c826 := d826 e h685 h708 h709 h712 h798 h824
  have h827 : Sat e c827 := d827 e h740 h748 h756 h758 h759 h761 h762 h805
  have h828 : Sat e c828 := d828 e h729 h730 h732 h734 h735 h737 h738 h805
  have h829 : Sat e c829 := d829 e h507 h509 h511 h514 h807
  have h830 : Sat e c830 := d830 e h682 h699 h712 h726 h789 h827 h828 h829
  have h831 : Sat e c831 := d831 e h683 h695 h696 h699 h798 h824
  have h833 : Sat e c833 := d833 e h742 h750 h763 h769 h770 h772 h773 h805
  have h834 : Sat e c834 := d834 e h689 h719 h722 h726 h798 h824
  have h835 : Sat e c835 := d835 e h745 h753 h766 h775 h778 h781 h782 h805
  have h836 : Sat e c836 := d836 e h531 h558 h559 h678 h679 h789 h798 h807 h824 h825 h826 h827 h828 h829 h830 h831 h833 h834 h835
  have h837 : Sat e c837 := d837 e h617 h627 h812 h816 h824
  have h838 : Sat e c838 := d838 e h526 h547 h548 h549 h621 h638 h747 h777 h780 h790 h792 h824 h828 h829 h836 h837
  have h839 : Sat e c839 := d839 e h632 h658 h667 h668 h816
  have h840 : Sat e c840 := d840 e h526 h547 h548 h617 h627 h633 h747 h777 h780 h790 h792 h816 h824 h828 h829 h836 h839
  have h841 : Sat e c841 := d841 e h526 h547 h549 h626 h643 h668 h670 h812 h824 h836 h840
  have h842 : Sat e c842 := d842 e h526 h547 h625 h642 h667 h669 h671 h790 h824 h836
  have h844 : Sat e c844 := d844 e h43 h54 h797
  have h845 : Sat e c845 := d845 e h35 h44 h806
  have h846 : Sat e c846 := d846 e h40 h55 h797 h806 h844 h845
  have h848 : Sat e c848 := d848 e h190 h197 h203 h210 h211 h212 h213 h822
  have h851 : Sat e c851 := d851 e h125 h140 h147 h149 h152 h811
  have h852 : Sat e c852 := d852 e h202 h217 h223 h795 h851
  have h853 : Sat e c853 := d853 e h188 h191 h194 h795 h808 h851 h852
  have h854 : Sat e c854 := d854 e h193 h222 h808 h853
  have h855 : Sat e c855 := d855 e h199 h214 h218 h219 h795 h851
  have h856 : Sat e c856 := d856 e h507 h524 h532 h536 h537 h792 h828
  have h857 : Sat e c857 := d857 e h524 h526 h528 h531 h807
  have h858 : Sat e c858 := d858 e h739 h751 h752 h854 h855
  have h859 : Sat e c859 := d859 e h509 h526 h539 h547 h548 h792 h828
  have h860 : Sat e c860 := d860 e h554 h555 h792 h824 h828 h829 h836 h857 h859
  have h861 : Sat e c861 := d861 e h196 h204 h207 h795 h851
  have h863 : Sat e c863 := d863 e h191 h795 h822 h851 h852 h855 h861
  have h864 : Sat e c864 := d864 e h238 h259 h266 h267 h268 h269 h821
  have h865 : Sat e c865 := d865 e h469 h471 h473 h474 h785
  have h866 : Sat e c866 := d866 e h154 h164 h803
  have h867 : Sat e c867 := d867 e h141 h146 h673 h683 h684 h688 h794 h800 h803 h851 h865 h866
  have h868 : Sat e c868 := d868 e h684 h700 h702 h703 h704 h817 h824 h857
  have h869 : Sat e c869 := d869 e h236 h252 h255 h256 h257 h258 h821
  have h872 : Sat e c872 := d872 e h124 h125 h128 h800
  have h873 : Sat e c873 := d873 e h538 h549 h556 h836
  have h875 : Sat e c875 := d875 e h537 h548 h555 h559 h807
  have h876 : Sat e c876 := d876 e h547 h817 h824 h826 h834 h836 h857 h873 h875
  have h877 : Sat e c877 := d877 e h225 h235 h237 h238 h239 h241 h242 h804 h857 h873
  have h878 : Sat e c878 := d878 e h231 h248 h261 h266 h270 h796 h804 h857 h873 h877
  have h879 : Sat e c879 := d879 e h297 h312 h318 h334 h802 h824 h857 h873
  have h880 : Sat e c880 := d880 e h561 h571 h572 h573 h574 h575 h576 h577 h578 h579 h786
  have h882 : Sat e c882 := d882 e h339 h356 h365 h366 h367 h368 h369 h801 h824 h857 h873
  have h884 : Sat e c884 := d884 e h340 h357 h371 h372 h373 h374 h375 h801 h824 h857 h873
  have h885 : Sat e c885 := d885 e h536 h547 h554 h558 h807
  have h889 : Sat e c889 := d889 e h346 h363 h381 h385 h388 h390 h391 h801 h824 h857 h873
  have h890 : Sat e c890 := d890 e h337 h347 h350 h351 h352 h353 h354 h801 h824 h857 h873
  have h892 : Sat e c892 := d892 e h284 h301 h308 h315 h316 h317 h318 h319 h320 h784 h880
  have h893 : Sat e c893 := d893 e h281 h291 h294 h295 h296 h298 h784 h802 h824 h857 h873 h879 h880 h892
  have h895 : Sat e c895 := d895 e h393 h403 h404 h406 h410 h411 h818 h824 h829 h857 h873 h875 h885
  have h897 : Sat e c897 := d897 e h400 h417 h424 h435 h445 h446 h818 h824 h829 h857 h873 h875 h885
  have h899 : Sat e c899 := d899 e h398 h415 h422 h433 h440 h441 h818 h824 h829 h857 h873 h875 h885
  have h902 : Sat e c902 := d902 e h225 h235 h236 h237 h238 h239 h241 h242 h243 h787
  have h903 : Sat e c903 := d903 e h255 h261 h274 h276 h787 h813 h857 h873 h882 h884 h885 h889 h890
  have h904 : Sat e c904 := d904 e h693 h700 h712 h796
  have h905 : Sat e c905 := d905 e h528 h541 h554 h555 h556 h697 h726 h796 h817 h868 h904
  have h906 : Sat e c906 := d906 e h468 h476 h478 h480 h481 h810
  have h909 : Sat e c909 := d909 e h115 h132 h140 h795
  have h911 : Sat e c911 := d911 e h129 h144 h155 h162 h166 h811
  have h912 : Sat e c912 := d912 e h123 h132 h134 h136 h139 h811
  have h914 : Sat e c914 := d914 e h396 h413 h420 h427 h431 h432 h818 h824 h829 h857 h873 h875 h885
  have h915 : Sat e c915 := d915 e h299 h335 h793 h824 h857 h875 h879 h885 h892 h893 h895 h897 h899 h914
  have h916 : Sat e c916 := d916 e h752 h765 h779 h780 h860
  have h918 : Sat e c918 := d918 e h739 h741 h746 h747 h860
  have h919 : Sat e c919 := d919 e h751 h764 h776 h777 h792 h824 h828 h829 h857 h863 h875 h885 h911 h912 h916 h918
  have h920 : Sat e c920 := d920 e h507 h524 h532 h536 h537 h734 h751 h764 h776 h777 h792
  have h921 : Sat e c921 := d921 e h741 h764 h765 h863 h911 h912
  have h922 : Sat e c922 := d922 e h752 h779 h780 h856 h860
  have h923 : Sat e c923 := d923 e h191 h739 h746 h747 h792 h795 h822 h824 h828 h829 h851 h852 h855 h857 h861 h875 h885 h911 h912 h919 h920 h921 h922
  have h924 : Sat e c924 := d924 e h234 h251 h269 h273 h279 h903
  have h925 : Sat e c925 := d925 e h228 h245 h260 h813 h821 h857 h864 h873 h882 h884 h885 h889 h890 h924
  have h927 : Sat e c927 := d927 e h351 h377 h383 h385 h814
  have h928 : Sat e c928 := d928 e h344 h361 h368 h374 h383 h386 h389 h390 h788
  have h929 : Sat e c929 := d929 e h341 h358 h378 h380 h788 h814 h882 h884 h889 h890 h927 h928
  have h930 : Sat e c930 := d930 e h206 h792 h824 h828 h829 h857 h858 h861 h875 h885 h911 h912
  have h931 : Sat e c931 := d931 e h170 h171 h172 h175 h176 h177 h178 h822
  have h932 : Sat e c932 := d932 e h1 h11 h13 h17 h18 h19 h820 h824 h857 h873 h875 h885
  have h933 : Sat e c933 := d933 e h6 h36 h48 h49 h820 h824 h846 h857 h873 h875 h885 h932
  have h934 : Sat e c934 := d934 e h11 h20 h22 h23 h24 h27 h791
  have h935 : Sat e c935 := d935 e h33 h51 h791
  have h936 : Sat e c936 := d936 e h28 h37 h791 h806 h845 h934 h935
  have h937 : Sat e c937 := d937 e h32 h43 h50 h791
  have h938 : Sat e c938 := d938 e h691 h712 h721 h724 h726 h817 h824 h857 h873 h875 h885
  have h939 : Sat e c939 := d939 e h673 h678 h679 h817 h824 h857 h873 h875 h885 h936 h937 h938
  have h940 : Sat e c940 := d940 e h526 h533 h539 h546 h547 h548 h685 h708 h709 h712 h798
  have h941 : Sat e c941 := d941 e h232 h249 h267 h271 h685 h693 h700 h708 h709 h712 h796 h813 h857 h873 h882 h884 h885 h889 h890 h940
  have h942 : Sat e c942 := d942 e h630 h645 h651 h661 h815 h857 h873 h875
  have h943 : Sat e c943 := d943 e h620 h637 h651 h653 h654 h655 h812 h824 h857 h873 h885
  have h944 : Sat e c944 := d944 e h617 h619 h620 h626 h815 h857 h873 h875
  have h945 : Sat e c945 := d945 e h619 h636 h645 h647 h648 h649 h812 h824 h857 h873 h885
  have h946 : Sat e c946 := d946 e h627 h636 h637 h643 h815 h857 h873 h875
  have h947 : Sat e c947 := d947 e h617 h627 h630 h632 h633 h634 h812 h824 h857 h873 h885
  have h948 : Sat e c948 := d948 e h697 h817 h824 h857 h868 h873 h875 h878 h885 h904 h905 h938
  have h949 : Sat e c949 := d949 e h749 h754 h755 h808 h925
  have h950 : Sat e c950 := d950 e h751 h764 h776 h777 h856 h860
  have h951 : Sat e c951 := d951 e h225 h235 h239 h242 h746 h779 h792 h813 h824 h828 h829 h857 h864 h873 h875 h882 h884 h885 h889 h890 h929 h950
  have h952 : Sat e c952 := d952 e h225 h235 h238 h239 h240 h242 h813 h857 h873 h882 h884 h885 h889 h890
  have h953 : Sat e c953 := d953 e h534 h545 h550 h553 h807
  have h954 : Sat e c954 := d954 e h43 h47 h54 h678 h695 h719 h797 h932 h933 h938 h941 h948 h953
  have h955 : Sat e c955 := d955 e h11 h20 h22 h23 h24 h27 h175 h199 h218 h219 h791
  have h956 : Sat e c956 := d956 e h188 h196 h202 h902 h949 h950
  have h957 : Sat e c957 := d957 e h11 h20 h22 h23 h24 h27 h178 h202 h222 h223 h791
  have h958 : Sat e c958 := d958 e h194 h207 h902 h949 h950
  have h959 : Sat e c959 := d959 e h193 h206 h749 h754 h755 h808 h925 h931 h934 h950 h952 h955 h956 h957 h958
  have h961 : Sat e c961 := d961 e h472 h485 h494 h498 h499 h810 h938
  have h962 : Sat e c962 := d962 e h130 h145 h156 h163 h167 h811
  have h963 : Sat e c963 := d963 e h481 h492 h499 h503 h923 h962
  have h964 : Sat e c964 := d964 e h6 h23 h36 h47 h48 h49 h820 h824 h857 h873 h875 h885
  have h965 : Sat e c965 := d965 e h40 h54 h55 h678 h687 h695 h708 h718 h719 h721 h806 h932 h939 h953 h964
  have h967 : Sat e c967 := d967 e h470 h483 h489 h491 h492 h810 h938
  have h968 : Sat e c968 := d968 e h113 h117 h119 h122 h795 h811 h851 h909 h911 h912 h962
  have h969 : Sat e c969 := d969 e h127 h142 h153 h158 h161 h811
  have h970 : Sat e c970 := d970 e h739 h741 h746 h747 h856 h860
  have h971 : Sat e c971 := d971 e h475 h488 h497 h502 h810 h906 h923 h934 h938 h961 h962 h963 h965 h969
  have h972 : Sat e c972 := d972 e h752 h765 h779 h780 h856 h860
  have h974 : Sat e c974 := d974 e h931 h934 h950 h965 h970 h972
  have h975 : Sat e c975 := d975 e h231 h248 h261 h270 h274 h275 h276 h754 h787 h808 h864 h869 h902 h929 h950 h970 h972
  have h976 : Sat e c976 := d976 e h231 h248 h255 h261 h266 h270 h274 h275 h276 h787
  have h977 : Sat e c977 := d977 e h2 h20 h21 h24 h25 h26 h702 h799 h824 h875 h876 h885 h938
  have h978 : Sat e c978 := d978 e h739 h749 h751 h752 h754 h755 h808
  have h979 : Sat e c979 := d979 e h188 h196 h199 h202 h228 h234 h533 h546 h821 h846 h864 h869 h902 h925 h932 h938 h950 h964 h970 h972 h976 h977 h978
  have h980 : Sat e c980 := d980 e h621 h638 h659 h661 h783 h790 h824 h839 h841 h842 h857 h885 h916 h918 h950 h975 h978
  have h981 : Sat e c981 := d981 e h188 h196 h199 h202 h232 h249 h262 h267 h271 h278 h533 h546 h767 h768 h809 h813 h857 h873 h882 h884 h885 h889 h890 h902 h950 h970 h972 h976 h978 h979 h980
  have h982 : Sat e c982 := d982 e h741 h749 h764 h765 h767 h768 h809
  have h983 : Sat e c983 := d983 e h533 h546 h980
  have h984 : Sat e c984 := d984 e h188 h196 h199 h202 h233 h250 h263 h268 h272 h277 h279 h668 h670 h671 h812 h815 h824 h857 h873 h875 h885 h902 h942 h943 h944 h945 h946 h947 h976 h981 h982 h983
  have h985 : Sat e c985 := d985 e h626 h643 h661 h668 h670 h671 h812 h824 h857 h873 h885
  have h986 : Sat e c986 := d986 e h233 h250 h268 h272 h275 h277 h815 h857 h873 h875 h943 h945 h947 h985
  have h987 : Sat e c987 := d987 e h235 h245 h248 h249 h250 h251 h747 h777 h780 h821
  have h988 : Sat e c988 := d988 e h228 h245 h259 h260 h261 h263 h813 h857 h873 h882 h884 h885 h889 h890
  have h989 : Sat e c989 := d989 e h239 h260 h270 h271 h272 h273 h747 h777 h780 h821
  have h990 : Sat e c990 := d990 e h232 h234 h813 h821 h857 h873 h882 h884 h885 h889 h890 h950 h951 h952 h970 h972 h986 h988 h989
  have h991 : Sat e c991 := d991 e h475 h488 h497 h502 h503 h673 h689 h810 h848 h906 h931 h938 h941 h948 h950 h961 h967 h968 h969 h970 h972
  have h992 : Sat e c992 := d992 e h113 h175 h199 h210 h214 h218 h219 h679 h688 h722 h794 h851 h911 h912 h934 h938 h941 h962 h965 h967 h971 h991
  have h994 : Sat e c994 := d994 e h475 h488 h497 h502 h503 h810 h938
  have h995 : Sat e c995 := d995 e h113 h115 h117 h119 h122 h811
  have h996 : Sat e c996 := d996 e h754 h848 h855 h902 h911 h912 h929 h930 h931 h950 h962 h969 h970 h972 h976 h995
  have h998 : Sat e c998 := d998 e h172 h196 h203 h204 h206 h207 h968 h969
  have h999 : Sat e c999 := d999 e h228 h245 h260 h262 h263 h741 h749 h764 h765 h848 h855 h864 h865 h867 h868 h869 h872 h873 h875 h885 h902 h906 h911 h912 h931 h938 h961 h962 h967 h969 h976 h982 h994 h995 h998
  have h1000 : Sat e c1000 := d1000 e h234 h251 h264 h273 h276 h278 h279 h546 h741 h749 h764 h765 h804 h813 h857 h864 h873 h882 h884 h885 h889 h890 h999
  have h1001 : Sat e c1001 := d1001 e h533 h546 h659 h755 h783 h816 h838 h839 h842 h848 h855 h864 h906 h911 h912 h931 h938 h947 h950 h961 h962 h967 h969 h970 h972 h976 h985 h987 h990 h994 h995 h996 h1000
  have h1002 : Sat e c1002 := d1002 e h673 h679 h817 h824 h857 h873 h875 h885 h1001
  have h1005 : Sat e c1005 := d1005 e h292 h308 h312 h313 h314 h819 h827 h835 h857 h875 h885 h950 h970 h972
  have h1006 : Sat e c1006 := d1006 e h399 h416 h423 h434 h443 h444 h818 h824 h829 h857 h873 h875 h885
  have h1007 : Sat e c1007 := d1007 e h192 h199 h205 h218 h219 h220 h231 h248 h255 h261 h266 h270 h274 h275 h276 h546 h787 h804 h857 h873 h915 h1005 h1006
  have h1008 : Sat e c1008 := d1008 e h689 h697 h722 h796 h868 h873 h875 h885 h938 h941 h1002 h1007
  have h1009 : Sat e c1009 := d1009 e h194 h207 h219 h223 h821 h902 h924 h950 h970 h972 h976 h978 h986 h988
  have h1010 : Sat e c1010 := d1010 e h193 h206 h222 h678 h687 h695 h708 h718 h719 h754 h755 h808 h924 h925 h931 h950 h952 h953 h959 h965 h970 h972 h979 h982 h986 h988 h992 h1007 h1008 h1009
  have h1011 : Sat e c1011 := d1011 e h232 h249 h267 h271 h813 h857 h873 h882 h884 h885 h889 h890 h986 h1007 h1010
  have h1012 : Sat e c1012 := d1012 e h193 h206 h218 h222 h983 h1011
  have h1013 : Sat e c1013 := d1013 e h194 h207 h219 h223 h533 h545 h546 h678 h687 h718 h826 h834 h857 h875 h885 h974 h980 h984 h1002 h1011 h1012
  have h1014 : Sat e c1014 := d1014 e h241 h262 h274 h278 h982 h1013
  have h1015 : Sat e c1015 := d1015 e h225 h228 h231 h234 h982 h1013
  have h1016 : Sat e c1016 := d1016 e h251 h273 h279 h546 h749 h804 h857 h864 h873 h877 h950 h970 h972 h982 h1007 h1011 h1013 h1014 h1015
  have h1017 : Sat e c1017 := d1017 e h237 h252 h259 h263 h533 h545 h546 h687 h718 h826 h834 h857 h875 h885 h954 h977 h1002 h1007 h1011 h1014 h1015 h1016
  simpa [Sat,c1017] using h1017

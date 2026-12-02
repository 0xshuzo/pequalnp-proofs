import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_177.ChartTransfer
open scoped BigOperators
abbrev W := Fin 170
abbrev Sig := Fin 32
def words : Array Nat := #[227,229,233,355,357,369,419,425,433,453,457,465,483,485,489,497,1571,1574,1578,1763,1891,1955,2595,2598,2610,2787,2915,2979,3107,3114,3122,3299,3427,3491,3590,3594,3602,3619,3622,3626,3634,4677,4678,4684,4837,4965,5061,5257,5258,5260,5353,5545,5577,5734,5802,5836,6758,7338,7750,7818,8773,8774,8788,8933,9061,9157,9830,10513,10514,10516,10609,10673,10705,10854,11058,11092,11570,11846,12050,12357,12364,12372,12517,12645,12741,12806,12812,12820,12869,12870,12876,12884,13516,13862,13964,14676,14886,15124,15878,17545,17546,17560,17641,17833,17865,18090,18705,18706,18712,18801,18865,18897,19250,19626,19762,19864,20106,20242,20617,20620,20632,20713,20905,20937,21196,21514,21516,21528,21641,21642,21644,21656,22058,22092,22936,23594,23832,24074,24849,24852,24856,24945,25009,25041,25428,26008,26642,26644,26648,26897,26898,26900,26904,27186,27220,27698,27800,28178,28876,29012,29080,29324,29460,29772,29976,30220,30804,30872,31252,31768]
def weights : Array Nat := #[1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,4,1,1,1,6,3,3,1,1,1,3,6,3,1,1,1,3,3,6,1,1,1,4,4,4,4,1,1,1,6,3,3,1,1,1,6,3,3,6,6,6,3,3,3,3,1,1,1,3,6,3,3,1,1,1,6,3,3,6,6,6,3,3,3,1,1,1,3,3,6,1,1,1,4,4,4,4,3,3,3,3,3,3,6,1,1,1,3,6,3,3,1,1,1,3,6,3,3,6,6,6,3,3,1,1,1,3,3,6,3,1,1,1,4,4,4,4,3,3,3,3,3,6,1,1,1,3,3,6,3,3,1,1,1,4,4,4,4,3,3,3,3,6,6,6,6,3,3,3,3,6,3,3,6,6]
def decoders : Array Nat := #[0,0,1,5,2,6,9,30,3,7,10,29,12,27,24,20,4,8,11,28,13,26,23,19,14,25,22,18,21,17,16,0]
def litMasks : Array Nat := #[1496577676626844588240573268701473812127674924007423,1496576943141037814292917854926629232009081174491136,1496336382339847868387513557364522771556760566165430,1496520578307348225842702306550968335728314790448640,960546059261304993418374264853693311523846113582573,1390230560298303559030947425915841400955103642845632,1066679231110942978268787719979817281093467465908223,1496577676626844588239939443401359697426926572404736,474525200724447622130553387632809986191845895158651,1304664181520856453884656393282056178222880360169528,666124998211606339674788519199182625780312622301183,1496577676278395444514166107415091175896788020232192,365375060883914308875056154999340883809056849919,1403406858370690137553160239035312245674422826958848,31433078523747904781736036360560459250720805289976,1434829232212949121748212527374707677026183901382944,61748444413895466492360741326766135101491022624479,1465144598103096683458837232340913352876954118717447,93170818256154450687413029666161566453252097048575,1496212301565960673931698212546474471243865867157504,348449143726407161286382636230886903775231,830452678415238248565784749502291186347362301706240,191913495105988134355916875419417633904794563837895,1022052475902396966110019881068663825935829028848772,633825300114114700748351602687,429898445515901609971785548721656531034207458099200,106347116328541029209625842785632411172571281161791,536031617365539594822199003847780500603828810424850,57098319496362397870962150505476399360133558783,241294286996719853059711336951040570914357841993,733485806773947655413774844580118593749516287,0]
def word (w : W) := words[w.val]!
def weight (w : W) := weights[w.val]!
def literal (v : Nat) (s : Sig) : Bool :=
  if s.val == 0 then false else if s.val == 31 then true else
    let q := decoders[s.val]!
    v.testBit (q % 16) != (decide (q ≥ 16))
def lit (s : Sig) := litMasks[s.val]!
def fails (C : Finset Sig) (w : W) : Bool :=
  decide (∀ s ∈ C, (lit s).testBit w.val = true)
def charge (C : Finset Sig) : Nat := ∑ w : W, if fails C w then weight w else 0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def sig (f : Fin 5 → Bool) : Sig :=
  ⟨((∑ i : Fin 5, if f i then 2^i.val else 0) % 32), Nat.mod_lt _ (by decide)⟩
theorem atOwner : ∀ (f : Fin 5 → Bool) (j : Fin 5), (sig f).val.testBit j.val = f j := by decide +kernel
theorem literal_sign : ∀ (f : Fin 5 → Bool) (b : Bool) (w : W),
    (lit (sig (fun r => f r == b))).testBit w.val =
      !(literal (word w) (sig f) == b) := by decide +kernel
theorem owners (w : W) : ∃ i j : Fin 5, i ≠ j ∧
    literal (word w) (sig (fun r => decide (r=i))) = true ∧
    literal (word w) (sig (fun r => decide (r=j))) = true := by
  exact (by decide +kernel : ∀ w : W, ∃ i j : Fin 5, i ≠ j ∧
    literal (word w) (sig (fun r => decide (r=i))) = true ∧
    literal (word w) (sig (fun r => decide (r=j))) = true) w

def restricted (keep : W → Bool) : Nat := ∑ w : W, if keep w then weight w else 0
theorem full_mass : restricted (fun _ => true) = 500 := by decide +kernel
def Cap : Prop := ∀ C : Finset Sig,
    (∀ j : Fin 5, ∃ s ∈ C, s.val.testBit j.val = true) → charge C ≤ 60
theorem budget {n : Nat} (valid : Cap) (cs : Fin n → Finset Sig) (keep : W → Bool)
    (row : ∀ i (j : Fin 5), ∃ s ∈ cs i, s.val.testBit j.val = true)
    (reject : ∀ w, keep w = true → ∃ i, fails (cs i) w = true) :
    restricted keep ≤ 60 * n := by
  have low (w : W) : (if keep w then weight w else 0) ≤
      ∑ i : Fin n, if fails (cs i) w then weight w else 0 := by
    cases hk : keep w with
    | false => simp
    | true =>
      obtain ⟨i,hi⟩ := reject w hk
      have h := Finset.single_le_sum (f := fun i : Fin n => if fails (cs i) w then weight w else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simpa [hi] using h
  calc
    restricted keep ≤ ∑ w : W, ∑ i : Fin n, if fails (cs i) w then weight w else 0 :=
      Finset.sum_le_sum (fun w _ => low w)
    _ = ∑ i : Fin n, charge (cs i) := by unfold charge; rw [Finset.sum_comm]
    _ ≤ ∑ _i : Fin n, 60 := Finset.sum_le_sum (fun i _ => valid (cs i) (row i))
    _ = 60 * n := by simp [Nat.mul_comm]

theorem lift {V : Type} [DecidableEq V] {n : Nat} (valid : Cap)
    (raw : Fin 5 → V) (single : Fin 5 → V → Bool)
    (canonical : ∀ i j, single i (raw j) = decide (i=j))
    (cs : Fin n → Finset (V × Bool)) (keep : W → Bool)
    (rows : ∀ i j, ∃ q ∈ cs i, single j q.1 = q.2)
    (excluded : ∀ w : W, keep w = true → ∃ i, ∀ q ∈ cs i,
      literal (word w) (sig (fun j => single j q.1)) ≠ q.2) :
    restricted keep ≤ 60 * n := by
  let project (q : V × Bool) := sig (fun j => single j q.1 == q.2)
  let ds (i : Fin n) := (cs i).image project
  apply budget valid ds keep
  · intro i j
    obtain ⟨q,hq,hs⟩ := rows i j
    refine ⟨project q, Finset.mem_image_of_mem _ hq, ?_⟩
    simp [project,atOwner,hs]
  · intro w h
    obtain ⟨i,hi⟩ := excluded w h
    refine ⟨i, ?_⟩
    unfold fails
    apply decide_eq_true
    intro s hs
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hs
    change (lit (sig (fun j => single j q.1 == q.2))).testBit w.val = true
    rw [literal_sign]
    simp [hi q hq]

theorem nine {V : Type} [DecidableEq V] {n : Nat} (valid : Cap)
    (raw : Fin 5 → V) (single : Fin 5 → V → Bool)
    (canonical : ∀ i j, single i (raw j) = decide (i=j))
    (cs : Fin n → Finset (V × Bool))
    (rows : ∀ i j, ∃ q ∈ cs i, single j q.1 = q.2)
    (excluded : ∀ a : V → Bool, (∃ i j, i ≠ j ∧ a (raw i) = true ∧ a (raw j) = true) →
        ∃ i, ∀ q ∈ cs i, a q.1 ≠ q.2) : 9 ≤ n := by
  have bd := lift valid raw single canonical cs (fun _ => true) rows (by
    intro w _
    apply excluded (fun v => literal (word w) (sig (fun j => single j v)))
    obtain ⟨i,j,ne,hi,hj⟩ := owners w
    exact ⟨i,j,ne,by simpa only [canonical] using hi,by simpa only [canonical] using hj⟩)
  rw [full_mass] at bd
  omega
end PEqualNP.Outside.L_pcx_177.ChartTransfer

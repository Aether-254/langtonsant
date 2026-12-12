import VirginFront

/-!
# A three-column corner certificate

The cropped patch is (0,0),…,(2,3). Masks record black cells in row
order, least significant bit at (0,0). Two independent closure checks
use the invariant axis parity of each possible entry. The mask lists
are witnesses only; the kernel verifies all permitted transitions.
-/
namespace LangtonsAnt.VirginCorner.Wide

def Inside (p : Point) := 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3
def Legal (p : Point) := p.1 ≤ 2 ∧ (0 ≤ p.1 → p.2 ≤ 3)

private instance (p : Point) : Decidable (Inside p) := by unfold Inside;infer_instance
private instance (p : Point) : Decidable (Legal p) := by unfold Legal;infer_instance

private def idx (p : Point) := p.1.toNat + 3*p.2.toNat

private def evenMasks : List Nat :=
  [0,2,3,8,9,10,11,32,33,34,35,38,39,40,41,42,
  43,46,47,130,138,139,152,153,154,155,160,162,163,166,168,169,
  170,171,172,174,175,184,185,186,187,190,191,512,513,514,515,520,
  521,522,523,544,545,546,547,550,551,552,553,554,555,558,559,576,
  578,579,584,585,586,587,608,609,610,611,614,615,616,617,618,619,
  622,623,640,641,642,643,648,649,650,651,656,657,658,659,664,665,
  666,667,672,673,674,675,676,677,678,679,680,681,682,683,684,685,
  686,687,688,689,690,691,694,695,696,697,698,699,702,703,706,714,
  715,728,729,730,731,736,738,739,742,744,745,746,747,748,750,751,
  760,761,762,763,766,767]

private def oddMasks : List Nat :=
  [0,1,4,5,6,7,16,17,19,20,21,22,23,28,29,30,
  31,64,65,68,69,70,71,72,73,76,77,78,79,80,81,82,
  83,84,85,86,87,88,89,91,92,93,94,95,260,261,268,269,
  276,277,279,308,309,310,311,316,317,318,319,324,325,332,333,340,
  341,342,343,348,349,351,372,373,374,375,380,381,382,383,1040,1041,
  1042,1043,1044,1045,1046,1047,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,
  1114,1115,1116,1117,1118,1119,1216,1217,1220,1221,1222,1223,1224,1225,1228,1229,
  1230,1231,1232,1233,1234,1235,1236,1237,1238,1239,1240,1241,1243,1244,1245,1246,
  1247,1284,1285,1300,1301,1302,1303,1309,1332,1333,1334,1335,1344,1345,1347,1348,
  1349,1350,1351,1356,1357,1360,1361,1363,1364,1365,1366,1367,1372,1373,1374,1375,
  1376,1377,1378,1379,1380,1381,1382,1383,1392,1393,1394,1395,1396,1397,1398,1399,
  1400,1401,1402,1403,1404,1405,1406,1407,1476,1477,1484,1485,1492,1493,1494,1495,
  1500,1501,1503,1524,1525,1526,1527,1532,1533,1534,1535]

private def masks (a : Int) := if a = 0 then evenMasks else oddMasks

private def table : List Nat → Nat
  | [] => 0
  | m::ms => 2^m ||| table ms

private theorem table_mem (ms : List Nat) (m : Nat) :
    (table ms).testBit m = true ↔ m ∈ ms := by
  induction ms with
  | nil => simp [table]
  | cons b ms ih =>
    rw [table,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,
      List.mem_cons,eq_comm (a := b)]

private def check (a : Int) : Nat → Nat → Point → Direction → Bool
  | 0,m,p,_ => !decide (Legal p) || (!decide (Inside p) && (table (masks a)).testBit m)
  | n+1,m,p,d =>
    if ¬ Legal p then true
    else if Inside p then
      let e := turn (m.testBit (idx p)) d
      check a n (m ^^^ 2^(idx p)) (move p e) e
    else (table (masks a)).testBit m

private def testEven (m : Nat) : Bool :=
  check 0 20 m (0,1) .east && check 0 20 m (0,3) .east &&
  check 0 20 m (0,0) .north && check 0 20 m (2,0) .north

private def testOdd (m : Nat) : Bool :=
  check 1 20 m (0,0) .east && check 1 20 m (0,2) .east && check 1 20 m (1,0) .north

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
private theorem closure_even : evenMasks.all testEven = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
private theorem closure_odd : oddMasks.all testOdd = true := by decide +kernel

private def outcome (m : Nat) : Bool :=
  m.testBit 0 || m.testBit 3 || m.testBit 6 || m.testBit 9 ||
  !(m.testBit 10 || m.testBit 11) ||
  (m.testBit 10 && (m.testBit 4 || (m.testBit 8 && m.testBit 2)))

private theorem finish (a : Int) (m : Nat) (h : m ∈ masks a) : outcome m = true := by
  have ht : (masks a).all outcome = true := by unfold masks;split <;> decide +kernel
  exact List.all_eq_true.mp ht m h

private theorem idx_inj {p q : Point} (hp : Inside p) (hq : Inside q)
    (he : idx p = idx q) : p = q := by
  unfold idx at he
  unfold Inside at hp hq
  apply Prod.ext <;> omega

private def Matches (u : State) (m : Nat) :=
  ∀ p, Inside p → u.board p = m.testBit (idx p)

private theorem matches_step {u : State} {m : Nat} (hm : Matches u m) (hi : Inside u.pos) :
    Matches (step u) (m ^^^ 2^idx u.pos) := by
  intro p hp
  change flip u.board u.pos p = _
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases he : p = u.pos
  · subst p;simp [hm _ hi]
  · have hh : idx u.pos ≠ idx p := fun h => he (idx_inj hp hi h.symm)
    simp [flip_other _ he,hm p hp,hh]

private def Safe (u : State) :=
  ∃ m, Matches u m ∧ ∃ n, check (axisParity u) n m u.pos u.dir = true

private theorem outside {u : State} (hl : Legal u.pos) (ho : ¬ Inside u.pos) :
    Safe u ↔ ∃ m ∈ masks (axisParity u), Matches u m := by
  constructor
  · rintro ⟨m,hm,n,hn⟩
    refine ⟨m,?_,hm⟩
    cases n <;> simpa [check,ho,hl,table_mem] using hn
  · rintro ⟨m,ha,hm⟩
    exact ⟨m,hm,0,by simp [check,hl,ho,ha,table_mem]⟩

private theorem entries {p q : Point} {d : Direction}
    (h : move p d = q) (hl : Legal p) (ho : ¬ Inside p) (hi : Inside q) :
    (q = (0,1) ∧ d = .east) ∨ (q = (0,3) ∧ d = .east) ∨
    (q = (0,0) ∧ d = .north) ∨ (q = (2,0) ∧ d = .north) ∨
    (q = (0,0) ∧ d = .east) ∨ (q = (0,2) ∧ d = .east) ∨ (q = (1,0) ∧ d = .north) := by
  subst q
  cases d <;> simp [move,Legal,Inside,Prod.ext_iff] at hl ho hi ⊢ <;> omega

private theorem from_outside {p : Point} {v : State} {m : Nat} (h : move p v.dir = v.pos)
    (hl : Legal p) (ho : ¬ Inside p) (hi : Inside v.pos)
    (ha : m ∈ masks (axisParity v)) (hm : Matches v m) : Safe v := by
  have ht (he : m ∈ evenMasks) := List.all_eq_true.mp closure_even _ he
  have hu (he : m ∈ oddMasks) := List.all_eq_true.mp closure_odd _ he
  simp only [testEven,testOdd,Bool.and_eq_true] at ht hu
  refine ⟨m,hm,20,?_⟩
  obtain ⟨b,q,d⟩ := v
  rcases entries h hl ho hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (ht ha).1.1.1
  · exact (ht ha).1.1.2
  · exact (ht ha).1.2
  · exact (ht ha).2
  · exact (hu ha).1.1
  · exact (hu ha).1.2
  · exact (hu ha).2

private theorem step_safe {u : State} (h : Safe u) (hl : Legal u.pos) (hn : Legal (step u).pos) :
    Safe (step u) := by
  by_cases hi : Inside u.pos
  · obtain ⟨m,hm,t,ht⟩ := h
    cases t with
    | zero => simp [check,hi,hl] at ht
    | succ t =>
      refine ⟨_,matches_step hm hi,t,?_⟩
      rw [check,ite_eq_right (show ¬ ¬ Legal u.pos from fun he => he hl),
        ite_eq_left hi,← hm _ hi] at ht
      rw [axisParity_step];exact ht
  · obtain ⟨m,ha,hm⟩ := (outside hl hi).mp h
    have hv : m ∈ masks (axisParity (step u)) := by rw [axisParity_step];exact ha
    have hx : Matches (step u) m := by
      intro p hp
      change flip u.board u.pos p = _
      rw [flip_other _ (show p ≠ u.pos from fun he => hi (he ▸ hp)),hm _ hp]
    by_cases he : Inside (step u).pos
    · exact from_outside rfl hl hi he hv hx
    · exact (outside hn he).mpr ⟨m,hv,hx⟩

theorem base_patch (s : State) (n : Nat)
    (hs : s.pos.1 < 0) (ht : (run s n).pos.1 < 0)
    (hi : ∀ p, Inside p → s.board p = false)
    (hl : ∀ i ≤ n, Legal (run s i).pos)
    (hc : ∀ y : Int, 0 ≤ y → y ≤ 3 → (run s n).board (0,y) = false)
    (hp : (run s n).board (1,3) = true ∨ (run s n).board (2,3) = true) :
    (run s n).board (1,3) = true ∧ ((run s n).board (1,1) = true ∨
      ((run s n).board (2,2) = true ∧ (run s n).board (2,0) = true)) := by
  have h (i : Nat) (hii : i ≤ n) : Safe (run s i) := by
    induction i with
    | zero =>
      apply (outside (hl 0 (by omega)) (by rw [run_zero];unfold Inside;omega)).mpr
      refine ⟨0,by unfold masks;split <;> exact List.mem_cons.mpr (Or.inl rfl),?_⟩
      intro q hq
      rw [run_zero,hi _ hq]
      exact (Nat.testBit_lt_two_pow (Nat.pow_pos (by decide))).symm
    | succ i ih => exact step_safe (ih (by omega)) (hl _ (by omega)) (hl _ hii)
  obtain ⟨m,ha,hm⟩ := (outside (hl n (Nat.le_refl _)) (by unfold Inside;omega)).mp
    (h _ (Nat.le_refl _))
  have he := finish _ _ ha
  have h₀ : m.testBit 0 = false := (hm (0,0) (by decide)).symm.trans (hc 0 (by decide) (by decide))
  have h₁ : m.testBit 3 = false := (hm (0,1) (by decide)).symm.trans (hc 1 (by decide) (by decide))
  have h₂ : m.testBit 6 = false := (hm (0,2) (by decide)).symm.trans (hc 2 (by decide) (by decide))
  have h₃ : m.testBit 9 = false := (hm (0,3) (by decide)).symm.trans (hc 3 (by decide) (by decide))
  have hh : (m.testBit 10 || m.testBit 11) = true :=
    (Bool.or_eq_true _ _).mpr (hp.imp (fun h => (hm (1,3) (by decide)).symm.trans h)
      (fun h => (hm (2,3) (by decide)).symm.trans h))
  rw [hm _ (by decide),hm _ (by decide),hm _ (by decide),hm _ (by decide)]
  simp only [outcome,h₀,h₁,h₂,h₃,hh,Bool.false_or,Bool.not_true,Bool.and_eq_true,
    Bool.or_eq_true] at he
  exact he

end LangtonsAnt.VirginCorner.Wide

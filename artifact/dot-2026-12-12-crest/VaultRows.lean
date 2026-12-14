import VaultCore

/-! # Stable rank survives the two independent local compressions -/
namespace LangtonsAnt.RankPorts.Vault.Word
open Triad (Rail vector nz rail rail_eq same_cell Row Legal)
open Delay (ranked)
variable (w : Word)

private theorem gap (ht : w.Trimmed) {i j : Nat} {t : Int} {r : Rail}
    (ha : w.active t) (hi : i ∈ w.ids t r) (hj : j ∈ w.ids t r)
    (hij : Drift.stableRank w.P w.read i < Drift.stableRank w.P w.read j) :
    w.clock i + 4 ≤ w.clock j := by
  obtain ⟨hi', hti, hri⟩ := w.ids_iff.mp hi
  obtain ⟨hj', htj, hrj⟩ := w.ids_iff.mp hj
  have hci := (same_cell _ _ _ _).mpr ⟨hti,hri⟩
  have hcj := (same_cell _ _ _ _).mpr ⟨htj,hrj⟩
  have hlt := (Drift.stableRank_lt_iff_stableTime_lt w.drift nz hi' hj'
    (hci.trans hcj.symm)).mp hij
  have xi := w.horizontal_clock i
  have xj := w.horizontal_clock j
  rw [inDir_horizontal_eq, hti] at xi
  rw [inDir_horizontal_eq, htj] at xj
  rw [rail_eq] at hri hrj
  have hr : w.lift (wordPos w.read i) - w.lift (wordPos w.read j) =
      Drift.lift vector (wordPos w.read i) - Drift.lift vector (wordPos w.read j) := by
    obtain ⟨z,hz⟩ := hci.trans hcj.symm
    have hx := congrArg Prod.fst hz
    simp [lift, vector, Drift.lift, addPoint, scalePoint] at hx ⊢
    omega


  have hiw : i ∈ w.window.live := w.live_iff.mpr ⟨hi',hti.symm ▸ ha⟩
  have hjw : j ∈ w.window.live := w.live_iff.mpr ⟨hj',htj.symm ▸ ha⟩
  have hg : w.gauge i = w.gauge j := by unfold gauge;rw [hti,htj]
  apply w.window.gap ht.2.1 w.axis w.gauge hiw hjw hg
  let a := Drift.lift vector (wordPos w.read i)
  let b := Drift.lift vector (wordPos w.read j)
  change (i : Int) - w.P*a < (j : Int) - w.P*b at hlt
  change w.axis i - w.axis j = a-b at hr
  have hmul := congrArg ((w.P : Int)*·) hr
  simp only [Int.mul_sub] at hmul
  change (i : Int) - w.P*w.axis i + 4 ≤ j - (w.P : Int)*w.axis j
  have hp := w.period
  have align (n : Int) : ((w.P : Int)*n)%4 = (2*n)%4 := by
    rw [Int.mul_emod,show (w.P : Int)%4 = 2 by omega]
    omega
  have ax := align (w.axis i)
  have ay := align (w.axis j)
  unfold axis lift at ax ay hmul ⊢
  omega

def event (side : Bool) (i : Nat) : Event Int :=
  ⟨w.clock i, alpha w.read i == side, beta w.read i == side⟩

def row (side : Bool) (t : Int) : Triad.Row Int :=
  fun r => (w.ids t r).map (w.event side)

private theorem exits {t : Int} {r : Rail} {i : Nat} (s : Bool)
    (hi : i ∈ w.ids t r) :
    (w.event s i).exits = ((w.event s i).enters ^^
      (parity t ^^ decide (Drift.stableRank w.P w.read i % 2 = 1))) := by
  rw [← Drift.consistentWord_stableRank_color w.ok (w.ids_iff.mp hi).1]
  have eq (d : Direction) (b : Bool) :
      (decide (turn b d = .north ∨ turn b d = .east) == s) =
      ((decide (d = .south ∨ d = .west) == s) ^^ ((!d.horizontal) ^^ b)) := by
    cases d <;> cases b <;> cases s <;> rfl
  have hp : parity t = !(inDir w.read i).horizontal := by
    rw [inDir_horizontal_eq, (w.ids_iff.mp hi).2.1]
    by_cases h : t % 2 = 0
    · simp [parity, h]
    · simp [parity, show t % 2 = 1 by omega]
  rw [hp]
  exact eq (inDir w.read i) (w.read i)

theorem legal (ht : w.Trimmed) (side : Bool) (t : Int) (ha : w.active t) : Triad.Legal (parity t) (w.row side t) := by
  intro r
  constructor
  · rw [alternating_iff]
    intro k hk
    simp only [row, ids, ranked, List.length_map, List.length_range] at hk
    obtain ⟨hi, he⟩ := Delay.atRank_ok w.drift nz hk
    simp only [row, ids, ranked, List.getElem_map, List.getElem_range]
    have hm := (Delay.ranked_perm w.drift nz _).mem_iff.mpr hi
    have hx := w.exits (t:=t) (r:=r) side hm
    change Drift.stableRank w.P w.read (Delay.atRank vector w.P w.read (Triad.cell w.anchor t r) k) = k at he
    rw [he] at hx
    exact hx
  · rw [Gapped, row, List.pairwise_map]
    exact (Delay.ranked_lt w.drift nz _).imp_of_mem
      (fun {_ _} hi hj h => w.gap ht (t:=t) (r:=r) ha hi hj h)


end LangtonsAnt.RankPorts.Vault.Word

import PelagicShift

/-!
# Transport of stable ranks through a saturated edge

A phase shift which sends every visit of one translating class into
another, with the same score increment and without increasing class
size, has no room to skip stable ranks. This gives color transport.
Neither a short period nor a bound on the class size is required.
-/
namespace LangtonsAnt.OddTransit.Reef
open TwoCellDiagonal Light Current Pelagic Wall
open RankPorts (laneOK)
open RankPorts.Peek (laneMin)
open RankPorts.Pressure (count)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

open RankPorts.Delay (atRank atRank_ok)
variable {l : Int} {i j : Nat}

theorem class_cell (hz : layer (wordDrift P r)=0) (hi : i∈cell P r t l) :
    cell P r t l = Drift.classPhases (wordDrift P r) P r (wordPos r i) := by
  obtain ⟨hi,hl⟩ := List.mem_filter.mp hi
  have ht := (mem_layerPhases.mp hi).2
  rw [beq_iff_eq] at hl
  simp only [cell,layerPhases,List.filter_filter,Drift.classPhases]
  apply List.filter_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  simp [same_lane_iff hz,atRow,ht,hl,and_comm]

theorem phase_lt (hi : i∈cell P r t l) : i<P := (mem_layerPhases.mp (List.mem_filter.mp hi).1).1

theorem rank_lt (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0) (hi : i∈cell P r t l) :
    Drift.stableRank P r i < (cell P r t l).length := by
  rw [class_cell hz hi]
  exact Drift.stableRank_lt_class_length rfl h.2.1 ((class_cell hz hi) ▸ hi)

theorem rank_unique (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hi : i∈cell P r t l) (hj : j∈cell P r t l)
    (he : Drift.stableRank P r i = Drift.stableRank P r j) : i=j := by
  have hc := class_cell hz hi
  rw [hc] at hi hj
  exact Drift.stableRank_injective_on_class rfl h.2.1 hi hj he

theorem rank_score (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) (hi : i∈cell P r t l) (hj : j∈cell P r t l) :
    Drift.stableRank P r i < Drift.stableRank P r j ↔ score P r i < score P r j := by
  have f {a b : Nat} (ha : a∈cell P r t l) (hb : b∈cell P r t l)
      (hl : Drift.stableRank P r a < Drift.stableRank P r b) :
      score P r a < score P r b := by
    have he := class_cell hz hb
    have hp := phase_lt ha
    rw [he] at ha
    exact Spark.score_lt h hk (phase_lt hb) hp (Drift.mem_classPhases.mp ha).2 hl
  refine ⟨f hi hj,?_⟩
  intro ho
  rcases Nat.lt_trichotomy (Drift.stableRank P r i) (Drift.stableRank P r j) with hl|hl|hl
  · exact hl
  · have := rank_unique h hz hi hj hl
    subst j
    omega
  · have := f hj hi hl
    omega

private theorem rigid {n : Nat} (g : Nat → Nat)
    (hm : ∀ a b, a<b → b<n → g a<g b) (hb : ∀ a, a<n → g a<n) (a : Nat) (ha : a<n) :
    g a=a := by
  have lower (i : Nat) (hi : i<n) : i ≤ g i := by
    induction i with
    | zero => omega
    | succ j ih =>
      have := hm j (j+1) (by omega) hi
      have := ih (by omega)
      omega
  have upper (d i : Nat) (hi : i+d+1=n) : g i+d<n := by
    induction d generalizing i with
    | zero => simpa using hb i (by omega)
    | succ j ih =>
      have := ih (i+1) (by omega)
      have := hm i (i+1) (by omega) (by omega)
      omega
  have := lower a ha
  have := upper (n-a-1) a (by omega)
  omega

theorem transport (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) {u m c : Int} (f : Nat → Nat)
    (hc : (cell P r u m).length ≤ (cell P r t l).length)
    (hm : ∀ a∈cell P r t l, f a∈cell P r u m ∧ score P r (f a)=score P r a+c)
    (hi : i∈cell P r t l) :
    Drift.stableRank P r (f i)=Drift.stableRank P r i ∧ r (f i)=r i := by
  let a := atRank (wordDrift P r) P r (wordPos r i)
  let g (j : Nat) := Drift.stableRank P r (f (a j))
  have spec (j : Nat) (hj : j < (cell P r t l).length) :
      a j ∈ cell P r t l ∧ Drift.stableRank P r (a j) = j := by
    rw [class_cell hz hi] at hj ⊢
    exact atRank_ok rfl h.2.1 hj
  have h₁ (j k : Nat) (hlt : j<k) (hk' : k<(cell P r t l).length) : g j < g k := by
    obtain ⟨hj,ej⟩ := spec j (by omega)
    obtain ⟨hp,ek⟩ := spec k hk'
    obtain ⟨fj,gj⟩ := hm _ hj
    obtain ⟨fk,gk⟩ := hm _ hp
    apply (rank_score h hz hk fj fk).mpr
    rw [gj,gk]
    exact Int.add_lt_add_right ((rank_score h hz hk hj hp).mp (by omega)) _
  have h₂ (j : Nat) (hj : j<(cell P r t l).length) : g j<(cell P r t l).length :=
    Nat.lt_of_lt_of_le (rank_lt h hz (hm _ (spec j hj).1).1) hc
  have eq := rank_unique h hz (spec _ (rank_lt h hz hi)).1 hi (spec _ (rank_lt h hz hi)).2
  have hr := rigid g h₁ h₂ _ (rank_lt h hz hi)
  unfold g at hr
  rw [eq] at hr
  refine ⟨hr,?_⟩
  rw [Drift.consistentWord_stableRank_color h (phase_lt (hm _ hi).1),
    Drift.consistentWord_stableRank_color h (phase_lt hi),hr]

end LangtonsAnt.OddTransit.Reef

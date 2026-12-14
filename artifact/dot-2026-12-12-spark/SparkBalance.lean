import SparkHeavy

/-!
# The two counts of traffic at a face agree

At time i the side of a cut is well defined even at a visit to
the row itself: use the entering edge. Its indicator changes by
one exit minus one entry, and telescopes over the word.
-/
namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal Wall
open Light (atRow neighbor OpenEnd Face FourLabel)
variable {P : Nat} {r : Nat → Bool} {t : Int} {b : Bool}

def traffic (P : Nat) (r : Nat → Bool) (t : Int) (x : Nat → Bool) (b : Bool) :=
  ((layerPhases P r t).filter (fun i => x i == b)).length

private def side (r : Nat → Bool) (t : Int) (b : Bool) (i : Nat) : Nat :=
  if (if b then t < atRow r i else atRow r i < t) ∨
      (atRow r i = t ∧ alpha r i = b) then 1 else 0

private theorem one_step (r : Nat → Bool) (t : Int) (b : Bool) (i : Nat) :
    side r t b i + (if atRow r i=t ∧ beta r i=b then 1 else 0) =
      side r t b (i+1) + (if atRow r i=t ∧ alpha r i=b then 1 else 0) := by
  have hd : inDir r (i+1) = outDir r i := rfl
  unfold side atRow
  rw [layer_wordPos_succ]
  cases b <;> cases ho : outDir r i <;>
    simp [alpha,beta,hd,ho,layerDelta] <;> grind

theorem traffic_succ (P : Nat) (r : Nat → Bool) (t : Int) (x : Nat → Bool) (b : Bool) :
    traffic (P+1) r t x b =
      traffic P r t x b + (if atRow r P=t ∧ x P=b then 1 else 0) := by
  unfold traffic layerPhases atRow
  rw [List.range_succ,List.filter_append,List.filter_append,List.length_append]
  by_cases ea : layer (wordPos r P) = t <;> by_cases eb : x P=b <;> simp [ea,eb]

private theorem account (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) :
    side r t b 0 + traffic P r t (beta r) b =
      side r t b P + traffic P r t (alpha r) b := by
  induction P with
  | zero => rfl
  | succ n ih =>
    have := one_step r t b n
    rw [traffic_succ,traffic_succ]
    omega

theorem balance (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (t : Int) (b : Bool) :
    traffic P r t (alpha r) b = traffic P r t (beta r) b := by
  have ea : alpha r P = alpha r 0 := by
    unfold alpha;rw [show inDir r P = inDir r 0 from h.1]
  have es : side r t b P = side r t b 0 := by
    unfold side;rw [ea,show atRow r P=atRow r 0 from hz]
  have := account P r t b
  omega

theorem total (P : Nat) (r : Nat → Bool) (t : Int) (x : Nat → Bool) (b : Bool) :
    traffic P r t x b + traffic P r t x (!b) = visits P r t := by
  induction P with
  | zero => rfl
  | succ n ih =>
    rw [traffic_succ,traffic_succ]
    have ee : visits (n+1) r t = visits n r t + (if atRow r n=t then 1 else 0) := by
      unfold visits layerPhases atRow
      rw [List.range_succ,List.filter_append,List.length_append]
      by_cases hh : layer (wordPos r n)=t <;> simp [hh]
    rw [ee]
    by_cases e : atRow r n=t
    · cases b <;> cases x n <;> simp [e] at ih ⊢ <;> omega
    · simp [e,ih]

theorem traffic_unique {x : Nat → Bool} {i j : Nat} (he : traffic P r t x b ≤ 1)
    (hi : i ∈ layerPhases P r t) (hj : j ∈ layerPhases P r t)
    (ei : x i=b) (ej : x j=b) : i=j := by
  apply Classical.byContradiction
  intro hn
  have hd : [i,j].Nodup := by simp [hn]
  have hs : [i,j] ⊆ (layerPhases P r t).filter (fun a => x a == b) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact List.mem_filter.mpr ⟨hi,by simp [ei]⟩
    · obtain rfl := List.eq_of_mem_singleton ha
      exact List.mem_filter.mpr ⟨hj,by simp [ej]⟩
  have hl : 2 ≤ traffic P r t x b := hd.length_le_of_subset hs
  omega

end LangtonsAnt.OddTransit.Spark

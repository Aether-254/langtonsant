import SparkCertified

/-!
# One transit of each sign at an odd row with at most seven visits
-/
namespace LangtonsAnt.OddTransit.Ray
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool} {t : Int} {b : Bool}

def transit (r : Nat → Bool) (b : Bool) (i : Nat) :=
  decide (alpha r i ≠ b ∧ beta r i = b)

private theorem counted (r : Nat → Bool) (l : List Nat) :
    (l.filter (transit r true)).length + (l.filter (fun i => alpha r i == true)).length =
    (l.filter (transit r false)).length + (l.filter (fun i => beta r i == true)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : alpha r a <;> cases hb : beta r a <;>
      simp only [List.filter_cons,transit,ha,hb] at ih ⊢ <;> simp at ih ⊢ <;> omega

def passages (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) :=
  (layerPhases P r t).filter (transit r b)

theorem balanced (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) (t : Int) :
    (passages P r t true).length = (passages P r t false).length := by
  have he := Spark.balance h hz t true
  have hc := counted r (layerPhases P r t)
  unfold Spark.traffic at he
  unfold passages
  omega

theorem twin_charge (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    {l : List Nat} (hn : l.Nodup) (hb : ∀ i ∈ l, i ∈ layerPhases P r t ∧ r i = true) :
    2*l.length ≤ visits P r t := by
  classical
  let f (i : Nat) := if hi : i ∈ l then
      Classical.choose (white_predecessor h hz (hb _ hi).1 (hb _ hi).2)
    else 0
  have hp (i : Nat) (hi : i ∈ l) :
      f i ∈ layerPhases P r t ∧ r (f i)=false ∧ predecessor P r i (f i) := by
    simp only [f,hi,↓reduceDIte]
    exact Classical.choose_spec (white_predecessor h hz (hb _ hi).1 (hb _ hi).2)
  have hmap : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hn
    intro i j hi hj ne eq
    have h₁ := (hp _ hi).2.2
    rw [eq] at h₁
    exact ne (predecessor_injective h (mem_layerPhases.mp (hb _ hi).1).1
      (mem_layerPhases.mp (hb _ hj).1).1 h₁ (hp _ hj).2.2)
  have nd : (l ++ l.map f).Nodup := by
    refine List.nodup_append.mpr ⟨hn,hmap,?_⟩
    intro i hi j hj e
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    have c := (hb _ hi).2
    rw [e,(hp _ ha).2.1] at c
    contradiction
  have sub : l ++ l.map f ⊆ layerPhases P r t := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact (hb _ hi).1
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact (hp _ ha).1
  have := nd.length_le_of_subset sub
  simpa [visits,Nat.two_mul] using this

theorem one_each (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (ht : t%2=1) (hv : visits P r t ≤ 7) (b : Bool) : (passages P r t b).length ≤ 1 := by
  have nod (s : Bool) : (passages P r t s).Nodup :=
    (List.nodup_range.filter _).filter _
  have nd : (passages P r t true ++ passages P r t false).Nodup := by
    refine List.nodup_append.mpr ⟨nod _,nod _,?_⟩
    intro i hi j hj eq
    subst j
    simp [passages,transit] at hi hj
    grind
  have dark (s : Bool) (i : Nat) (hi : i ∈ passages P r t s) :
      i ∈ layerPhases P r t ∧ r i = true := by
    obtain ⟨hi,hc⟩ := List.mem_filter.mp hi
    obtain ⟨ha,hb⟩ := of_decide_eq_true hc
    exact ⟨hi,black_of_through hi ht ha hb⟩
  have hb := twin_charge h hz (t:=t) nd (by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi <;> exact dark _ _ hi)
  rw [List.length_append,balanced h hz] at hb
  cases b <;> try rw [balanced h hz]
  all_goals omega

theorem unique_transit (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (ht : t%2=1) (hv : visits P r t ≤ 7)
    {i j : Nat} (hi : i ∈ layerPhases P r t) (hj : j ∈ layerPhases P r t)
    (ai : alpha r i ≠ b) (bi : beta r i=b) (aj : alpha r j ≠ b) (bj : beta r j=b) :
    i=j := by
  have h₁ := one_each h hz ht hv b
  have h₂ : i ∈ passages P r t b := List.mem_filter.mpr ⟨hi,by simp [transit,ai,bi]⟩
  have h₃ : j ∈ passages P r t b := List.mem_filter.mpr ⟨hj,by simp [transit,aj,bj]⟩
  have := List.length_pos_of_mem h₂
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (by omega : (passages P r t b).length=1)
  rw [ha] at h₂ h₃
  exact (List.eq_of_mem_singleton h₂).trans (List.eq_of_mem_singleton h₃).symm

end LangtonsAnt.OddTransit.Ray

import RelayBound

/-!
# One intercept suffices when both switch directions are counted

The first switch of either orientation ends a prefix that only
hits one side. Slow switches pay a single offset, so the required
time cutoff can be half that used in the directed estimate.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive.Relay
open Phase (inside)
noncomputable section

variable {A P Q : List Point} {s : State} {i j n d a b K : Nat}

def Solid (P Q : List Point) (s : State) (n : Nat) :=
  Ordered P Q s n ∧ Ordered Q P s n

def both (A P Q : List Point) (d : Nat) (s : State) (n : Nat) :=
  freq A P Q d s n + freq A Q P d s n

theorem Solid.pre (h : Solid P Q s n) (hi : i≤n) : Solid P Q s i :=
  ⟨h.1.pre hi,h.2.pre hi⟩

theorem Solid.bound (h : Solid P Q s n) (ha : Part A P Q)
    (hp : Bound P a b K) (hq : Bound Q a b K) :
    a*inside A s n ≤ b*n+K := by
  by_cases he : ∃ i<n, (run s i).pos∈P
  · obtain ⟨i,hi,hw⟩ := he
    have ht (j : Nat) (hj : j<n) : (run s j).pos∉Q := by
      rcases Nat.lt_trichotomy i j with hl|rfl|hl
      · exact fun hh => h.1 j hj hh i hl hw
      · exact ha.disjoint _ hw
      · exact h.2 i hi hw j hl
    rw [only ha ht]
    exact hp _ _
  · have ht (i : Nat) (hi : i<n) : (run s i).pos∉P := fun hh => he ⟨i,hi,hh⟩
    rw [only ha.symm ht]
    exact hq _ _

theorem pivot (ha : Part A P Q) (h : ¬Solid P Q s n) :
    ∃ i j, j<n ∧ Solid P Q s j ∧ (Arrow A P Q s i j ∨ Arrow A Q P s i j) := by
  let F j := (∃ i, Arrow A P Q s i j) ∨ (∃ i, Arrow A Q P s i j)
  have hh : ∃ j<n, F j := by
    by_cases ho : Ordered P Q s n
    · obtain ⟨i,j,hj,_,he⟩ := switch ha.symm (fun he => h ⟨ho,he⟩)
      exact ⟨j,hj,Or.inr ⟨i,he⟩⟩
    · obtain ⟨i,j,hj,_,he⟩ := switch ha ho
      exact ⟨j,hj,Or.inl ⟨i,he⟩⟩
  obtain ⟨j,hj,ht,hu⟩ := first _ hh
  have hs : Solid P Q s j := by
    constructor
    · apply Classical.byContradiction
      intro hn
      obtain ⟨i,k,hk,_,he⟩ := switch ha hn
      exact hu k hk (Or.inl ⟨i,he⟩)
    · apply Classical.byContradiction
      intro hn
      obtain ⟨i,k,hk,_,he⟩ := switch ha.symm hn
      exact hu k hk (Or.inr ⟨i,he⟩)
  rcases ht with ⟨i,he⟩|⟨i,he⟩
  · exact ⟨i,j,hj,hs,Or.inl he⟩
  · exact ⟨i,j,hj,hs,Or.inr he⟩

theorem undirected (ha : Part A P Q) (hp : Bound P a b K) (hq : Bound Q a b K)
    (hd : K≤b*d) (s : State) (n : Nat) :
    a*inside A s n ≤ b*n + K*(both A P Q d s n+1) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases ho : Solid P Q s n
    · exact Nat.le_trans (ho.bound ha hp hq)
        (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _)
    obtain ⟨i,j,hj,he,hw⟩ := pivot ha ho
    have hi : i<j := hw.elim (fun h => h.1) (fun h => h.1)
    have ht := ih (n-j) (by omega) (run s j)
    have hh := Adaptive.split A s j (n-j)
    rw [Nat.add_sub_of_le (by omega : j≤n)] at hh
    have hx := Nat.mul_add b j (n-j)
    rw [Nat.add_sub_of_le (by omega : j≤n)] at hx
    have hf := freq_tail A P Q d s j (n-j)
    have hg := freq_tail A Q P d s j (n-j)
    rw [Nat.add_sub_of_le (by omega : j≤n)] at hf hg
    rw [hh,Nat.mul_add]
    by_cases hu : j≤i+d
    · have hv : both A P Q d (run s j) (n-j)+1 ≤ both A P Q d s n := by
        unfold both
        rcases hw with hw|hw <;>
          have := hw.pay hu (show 0<n-j by omega) <;>
          rw [Nat.add_sub_of_le (by omega : j≤n)] at this <;> omega
      have hl := Nat.mul_le_mul_left K hv
      have := he.bound ha hp hq
      rw [Nat.mul_succ K]
      omega
    · have hv := Nat.add_le_add hf hg
      change both A P Q d (run s j) (n-j)≤both A P Q d s n at hv
      have hl := Nat.mul_le_mul_left K (Nat.add_le_add_right hv 1)
      have hr := (he.pre (i:=i+1) hi).bound ha hp hq
      have hz := Nat.mul_le_mul_left b (show i+1+d≤j by omega)
      rw [Nat.mul_add] at hz
      have hm : inside A s j=inside A s (i+1) :=
        hw.elim (fun h => h.nohit) (fun h => h.nohit)
      rw [hm]
      omega

end
end LangtonsAnt.RangePower.Root.Adaptive.Relay

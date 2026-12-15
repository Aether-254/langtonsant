import RelayClock

/-!
# Splitting at the first directed switch

The first target with a preceding source divides the window after a
prefix in which all hits in Q precede all hits in P. Use the last
source of this prefix so the intervening queries miss the patch.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive.Relay
open Phase (inside)
noncomputable section

variable {A P Q : List Point} {s : State} {i j n d T : Nat}

theorem first (f : Nat → Prop) (h : ∃ i<n, f i) :
    ∃ i<n, f i ∧ ∀ j<i, ¬f j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨i,hi,hf⟩ := h
    by_cases he : ∃ j<i, f j
    · obtain ⟨k,hk,ht⟩ := ih i hi he
      exact ⟨k,by omega,ht⟩
    · exact ⟨i,hi,hf,fun j hj hh => he ⟨j,hj,hh⟩⟩

theorem last (f : Nat → Prop) (h : ∃ i<n, f i) :
    ∃ i<n, f i ∧ ∀ j, i<j → j<n → ¬f j := by
  have he : ∃ i<n, f (n-1-i) := by
    obtain ⟨i,hi,hf⟩ := h
    exact ⟨n-1-i,by omega,by rwa [show n-1-(n-1-i)=i by omega]⟩
  obtain ⟨i,hi,hf,hw⟩ := first _ he
  refine ⟨n-1-i,by omega,hf,?_⟩
  intro j hj ht
  have := hw (n-1-j) (by omega)
  rwa [show n-1-(n-1-j)=j by omega] at this

def Ordered (P Q : List Point) (s : State) (n : Nat) : Prop :=
  ∀ j<n, (run s j).pos∈Q → ∀ i<j, (run s i).pos∉P

theorem Ordered.pre (ho : Ordered P Q s n) (hi : i≤n) : Ordered P Q s i :=
  fun j hj => ho j (Nat.lt_of_lt_of_le hj hi)

theorem switch (ha : Part A P Q) (ho : ¬Ordered P Q s n) :
    ∃ i j, j<n ∧ Ordered P Q s j ∧ Arrow A P Q s i j := by
  let F j := (run s j).pos∈Q ∧ ∃ i<j, (run s i).pos∈P
  have hw : ∃ j<n, F j := by
    apply Classical.byContradiction
    intro hh
    exact ho fun j hj hq i hi hp => hh ⟨j,hj,hq,i,hi,hp⟩
  obtain ⟨j,hj,⟨hq,hh⟩,hj'⟩ := first _ hw
  obtain ⟨i,hi,hp,hi'⟩ := last _ hh
  refine ⟨i,j,hj,fun k hk hv t ht hu => hj' k hk ⟨hv,t,ht,hu⟩,hi,hp,hq,?_⟩
  intro k hl hr hk
  rcases (ha.cover _).mp hk with he|he
  · exact hi' k hl hr he
  · exact hj' k hr ⟨he,i,hl,hp⟩

theorem Arrow.nohit (h : Arrow A P Q s i j) :
    inside A s j=inside A s (i+1) := by
  have hz : inside A (run s (i+1)) (j-(i+1))=0 := by
    apply Picket.Time.empty
    intro k hk
    unfold Mouth.Pocket.Ten.trace
    rw [←run_add]
    exact h.2.2.2 _ (by omega) (by omega)
  have ht := Adaptive.split A s (i+1) (j-(i+1))
  rwa [Nat.add_sub_of_le h.1,hz,Nat.add_zero] at ht

theorem Ordered.cleave (h : Ordered P Q s n) (ha : Part A P Q) :
    ∃ i≤n, (∀ j<i, (run s j).pos∉P) ∧ (∀ j, i≤j → j<n → (run s j).pos∉Q) := by
  by_cases he : ∃ i<n, (run s i).pos∈P
  · obtain ⟨i,hi,hp,hu⟩ := first _ he
    refine ⟨i,Nat.le_of_lt hi,hu,?_⟩
    intro j hl hr hq
    rcases Nat.eq_or_lt_of_le hl with rfl|hh
    · exact ha.disjoint _ hp hq
    · exact h j hr hq i hh hp
  · exact ⟨n,Nat.le_refl _,fun j hj hp => he ⟨j,hj,hp⟩,fun _ hl hr => by omega⟩

theorem only (ha : Part A P Q) (h : ∀ i<n, (run s i).pos∉Q) :
    inside A s n=inside P s n := by
  unfold inside Mouth.tally Mouth.times
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  simp [ha.cover,h _ (List.mem_range.mp hi)]

theorem Ordered.sum (h : Ordered P Q s n) (ha : Part A P Q) :
    ∃ i≤n, inside A s n=inside Q s i+inside P (run s i) (n-i) := by
  obtain ⟨i,hi,hp,hq⟩ := h.cleave ha
  have hw : inside A (run s i) (n-i)=inside P (run s i) (n-i) := by
    apply only ha
    intro j hj
    rw [←run_add]
    exact hq _ (by omega) (by omega)
  have ht := Adaptive.split A s i (n-i)
  rw [Nat.add_sub_of_le hi,only ha.symm hp,hw] at ht
  exact ⟨i,hi,ht⟩

end
end LangtonsAnt.RangePower.Root.Adaptive.Relay

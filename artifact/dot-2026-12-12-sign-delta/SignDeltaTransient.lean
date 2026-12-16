import SignDeltaTests

/-!
# Finite deadlines and pointwise transience

This is a question about finiteness at each time separately;
there is no common bound on the time from t to its deadline.
-/

namespace LangtonsAnt.SignTrace.Delta

def Transient (s : State) :=
  ∀ q, ∃ B, ∀ j, B≤j → (run s j).pos≠q

def FiniteAt (s : State) (t : Nat) := ∃ D, EndAt s t D

def All (s : State) := ∀ t, FiniteAt s t

def ActiveFinite (s : State) :=
  ∃ X : List Point, ∀ i, s.board (run s i).pos=true → (run s i).pos∈X

variable {s : State} {t T : Nat}

theorem nonrecurrent :
    Transient s ↔ ∀ q, ¬Recurrent (fun i => (run s i).pos) q := by
  constructor
  · intro ht q hq
    obtain ⟨B,hb⟩ := ht q
    obtain ⟨i,hi,hx⟩ := hq B
    exact hb i hi hx
  intro h q
  apply Classical.byContradiction
  intro hn
  apply h q
  intro B
  apply Classical.byContradiction
  intro hx
  exact hn ⟨B,fun j hj he => hx ⟨j,hj,he⟩⟩

theorem next_iff (ht : ∃ B, ∀ j, B≤j → ¬Same s t j) :
    FiniteAt s t ↔ FiniteAt s (t+1) := by
  obtain ⟨B,hb⟩ := ht
  have he (j : Nat) (hj : B≤j) : atSite s (t+1) j=atSite s t j :=
    Classical.byContradiction (fun hn => hb _ hj (difference_iff.mp hn))
  unfold FiniteAt
  rw [exists_iff,exists_iff]
  constructor
  · rintro ⟨C,hc⟩
    refine ⟨max B C,?_⟩
    intro j hj
    rw [he j (by omega),hc _ (by omega)]
  rintro ⟨C,hc⟩
  refine ⟨max B C,?_⟩
  intro j hj
  rw [←he j (by omega),hc _ (by omega)]

theorem pair_iff (h : FiniteAt s t) :
    FiniteAt s (t+1) ↔ ∃ B, ∀ j, B≤j → ¬Same s t j := by
  constructor
  · rintro ⟨E,g⟩
    obtain ⟨D,h⟩ := h
    exact ⟨max D E,fun _ => stops h g⟩
  intro ht
  exact (next_iff ht).mp h

theorem spread (ht : Transient s) (t : Nat) : FiniteAt s 0 ↔ FiniteAt s t := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih.trans (next_iff (ht (run s t).pos))

theorem transience (hh : ∀ t, T≤t → FiniteAt s t) : Transient s := by
  intro q
  by_cases hx : ∃ i, T≤i ∧ (run s i).pos=q
  · obtain ⟨i,hi,rfl⟩ := hx
    exact (pair_iff (hh i hi)).mp (hh (i+1) (by omega))
  exact ⟨T,fun j hj he => hx ⟨j,hj,he⟩⟩

theorem eventual :
    (∃ T, ∀ t, T≤t → FiniteAt s t) ↔ All s := by
  constructor
  · rintro ⟨T,h⟩
    have ht := transience h
    exact fun i => (spread ht i).mp ((spread ht T).mpr (h T (Nat.le_refl _)))
  intro hh
  exact ⟨0,fun t _ => hh t⟩

theorem outside (ht : Transient s) (X : List Point) :
    ∃ B, ∀ j, B≤j → (run s j).pos∉X := by
  induction X with
  | nil => exact ⟨0,by simp⟩
  | cons q X ih =>
    obtain ⟨B,hb⟩ := ih
    obtain ⟨C,hc⟩ := ht q
    refine ⟨max B C,?_⟩
    intro j hj hm
    exact (List.mem_cons.mp hm).elim (hc j (by omega)) (hb j (by omega))

theorem all_iff : All s ↔ Transient s ∧ ActiveFinite s := by
  constructor
  · intro h
    obtain ⟨D,hd⟩ := h 0
    refine ⟨transience (T:=0) (fun t _ => h t),
      (List.range D).map (fun i => (run s i).pos),?_⟩
    intro i hi
    refine List.mem_map.mpr ⟨i,List.mem_range.mpr ?_,rfl⟩
    apply Nat.lt_of_not_le
    intro hl
    have he : atSite s 0 i=true := hi
    rw [hd.clear _ hl] at he
    contradiction
  rintro ⟨ht,X,hX⟩ i
  apply (spread ht i).mp
  obtain ⟨B,hb⟩ := outside ht X
  exact exists_iff.mpr ⟨B,fun j hj =>
    Bool.eq_false_iff.mpr (fun he => hb j hj (hX j he))⟩

theorem finite_iff (hf : FiniteSupport s.board) : All s ↔ Transient s := by
  obtain ⟨X,hX⟩ := hf
  have ha : ActiveFinite s := ⟨X,fun _ hh => hX _ hh⟩
  rw [all_iff,and_iff_left ha]

end LangtonsAnt.SignTrace.Delta

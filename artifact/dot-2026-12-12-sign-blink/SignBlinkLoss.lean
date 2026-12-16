import SignBlinkReturn

/-!
# Every loss is inherited from the first P times

An equality at i<j that is lost after shifting by P must pull back
through every preceding common shift, even if it will be regained later.
Thus its gap is bounded by the last returns to the first P query sites.
-/

namespace LangtonsAnt.SignTrace.Grid.Blink

structure Loss (s : State) (T P i j : Nat) : Prop where
  start : T≤i
  order : i<j
  yes : Meets s i j
  no : ¬Meets s (i+P) (j+P)

def Width (s : State) (T P W : Nat) : Prop :=
  ∀ a b, T≤a → a<T+P → a<b → Meets s a b → b-a≤W

variable {s : State} {T P i j a b W : Nat}

theorem width (ht : Delta.Transient s) (T P : Nat) : ∃ W, Width s T P W := by
  let X := (List.range P).map (fun k => (run s (T+k)).pos)
  obtain ⟨B,hb⟩ := Delta.outside ht X
  refine ⟨B-T-1,?_⟩
  intro a b ha hl hr he
  have hm : (run s b).pos∈X :=
    List.mem_map.mpr ⟨a-T,List.mem_range.mpr (by omega),by rw [Nat.add_sub_cancel' ha];exact he⟩
  have := Nat.lt_of_not_le (fun h => hb _ h hm)
  omega

theorem retreats (h : NoPulse s T P) (hl : Loss s T P i j) (hd : P∣a) (ha : T+a≤i) :
    Meets s (i-a) (j-a) := by
  have he := hl.order
  apply Classical.byContradiction
  intro hn
  apply hl.no
  have hh := h _ _ (by omega) (by omega) hn a P hd (Nat.dvd_refl _)
    (by rw [show i-a+a=i by omega,show j-a+a=j by omega];exact hl.yes)
  rwa [show i-a+a=i by omega,show j-a+a=j by omega] at hh

theorem bounded (h : NoPulse s T P) (hp : 0<P) (hw : Width s T P W) (hl : Loss s T P i j) :
    j-i≤W := by
  let a := P*((i-T)/P)
  have hi := hl.start
  have hj := hl.order
  have hd : T+a≤i ∧ i-a<T+P := by
    have := Nat.mod_add_div (i-T) P
    have := Nat.mod_lt (i-T) hp
    unfold a
    omega
  have hh := retreats h hl (show P∣a from Nat.dvd_mul_right _ _) hd.1
  have := hw _ _ (by omega) hd.2 (by omega) hh
  omega

theorem unique_ordered (h : NoPulse s T P) (hl : Loss s T P i j) (hr : Loss s T P a b)
    (he : i%P=a%P) (hg : j-i=b-a) (ha : i≤a) : i=a ∧ j=b := by
  have hu := hl.start
  have hv := hl.order
  have hw := hr.order
  by_cases hi : i=a
  · omega
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he.symm)
  have ht := Nat.le_of_dvd (by omega) hd
  have hh := retreats h hr (Nat.dvd_sub hd (Nat.dvd_refl _)) (by omega)
  rw [show a-(a-i-P)=i+P by omega,show b-(a-i-P)=j+P by omega] at hh
  exact (hl.no hh).elim

theorem unique (h : NoPulse s T P) (hl : Loss s T P i j) (hr : Loss s T P a b)
    (he : i%P=a%P) (hg : j-i=b-a) : i=a ∧ j=b := by
  by_cases ha : i≤a
  · exact unique_ordered h hl hr he hg ha
  obtain ⟨rfl,rfl⟩ := unique_ordered h hr hl he.symm hg.symm (by omega)
  exact ⟨rfl,rfl⟩

end LangtonsAnt.SignTrace.Grid.Blink

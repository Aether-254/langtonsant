import SignAgeBlock

/-!
# Positive lower frequency in every actual limit

For a limit word, first visits are relative to the start of that
whole word, never reset at the beginning of a tested block. Thus
these blocks count genuinely distinct black discoveries.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Age

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {P D n i j a k N : Nat} {S : Nat → Prop}

def Dense (s : State) (D : Nat) :=
  ∀ a, ∃ j, a<j ∧ j<a+D ∧ Hunt.Black s j

theorem fresh (h : Next s i j) (hi : i<n) (hj : n≤j)
    (hb : readColor s j=true) : Hunt.Black (run s n) (j-n) := by
  constructor
  · intro m hm he
    rw [←run_add,←run_add,Nat.add_sub_cancel' hj] at he
    exact h.clear (n+m) (by omega) (by omega) (he.trans h.same.symm)
  rw [readColor,←run_add,Nat.add_sub_cancel' hj]
  exact hb

theorem in_block (h : FrequentOld s P D) (a : Nat) :
    ∃ B, ∀ n, B≤n → ∃ j, a<j ∧ j<a+D ∧ Hunt.Black (run s n) j := by
  obtain ⟨B,hb⟩ := ends_at h 0 a
  refine ⟨B,?_⟩
  intro n hn
  obtain ⟨i,j,_,hi,hj,hu,hv,_,hh,_⟩ := hb (n+a) (by omega)
  exact ⟨j-n,by omega,by omega,fresh hv (by omega) (by omega) hh⟩

theorem FrequentOld.dense (h : FrequentOld s P D) (hz : Cluster s z) : Dense z D := by
  intro a
  obtain ⟨B,hb⟩ := in_block h a
  obtain ⟨n,hn,_,he⟩ := hz (a+D) B
  obtain ⟨j,hj,ht,hh⟩ := hb n hn
  refine ⟨j,hj,ht,(Hunt.same (s:=run s n) ?_ ht).mp hh⟩
  intro i hi
  rw [readColor,←run_add]
  exact he i hi

theorem Dense.found (h : Dense z D) (k : Nat) : Hunt.Found k z (k*D) := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    obtain ⟨ts,hd,hl,he⟩ := ih
    obtain ⟨j,hj,ht,hb⟩ := h (k*D)
    have hn : j∉ts := fun hh => (Nat.not_lt_of_ge (Nat.le_of_lt hj)) (he j hh).1
    refine ⟨j::ts,List.nodup_cons.mpr ⟨hn,hd⟩,by rw [List.length_cons,hl],?_⟩
    intro i hi
    rw [Nat.succ_mul]
    rcases List.mem_cons.mp hi with rfl|hm
    · exact ⟨ht,hb⟩
    · exact ⟨by have := (he i hm).1;omega,(he i hm).2⟩

theorem Dense.infinite (h : Dense z D) : ¬Supply z := by
  rintro ⟨xs,hx⟩
  have he := (h.found (xs.length+1)).seen
  have hl := he.le_cap (show Cap z xs.length from
    ⟨xs,Nat.le_refl _,fun p => (hx.mem p).mpr⟩)
  omega

theorem FrequentOld.infinite (h : FrequentOld s P D) : Unlimited s :=
  fun _ hz => (h.dense hz).infinite

end LangtonsAnt.SignTrace.Grid.Local.Limit.Age

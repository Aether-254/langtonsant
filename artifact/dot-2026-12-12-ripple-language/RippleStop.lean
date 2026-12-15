import RippleStable

/-!
# The optimal data-dependent stopping rule

The input length here is the number of observed bits (N), rather than
the number of interior reads (n). Zero, one and two observations are
never enough to fix the key, even if the initial board is known blank.
-/
namespace LangtonsAnt.Ripple

variable {x y : Nat → Bool} {k : Bool} {m n N : Nat} {s : State}

def Possible (x : Nat → Bool) (k : Bool) (N m : Nat) :=
  ∃ s : State, Light s m ∧ key s=k ∧ Same (signal s) x N

def accepts (x : Nat → Bool) (k : Bool) (N m : Nat) : Bool :=
  check x false (N-2) && decide (bill (guess x k) (N-2) ≤ m)

def stop (x : Nat → Bool) (N m : Nat) : Option Bool :=
  if accepts x true N m=accepts x false N m then none else some (accepts x true N m)

theorem short (x : Nat → Bool) (k : Bool) (m : Nat) (h : N≤2) :
    Possible x k N m := by
  have ha : Realizes x k 0 m := minimal.mpr ⟨by simp [check],Nat.zero_le _⟩
  obtain ⟨b,hb,hk,he⟩ := ha
  exact ⟨b,hb,hk,he.limit h⟩

theorem accepts_iff : accepts x k N m=true ↔ Possible x k N m := by
  by_cases h : N<2
  · rw [iff_true_intro (short x k m (by omega : N≤2))]
    simp [accepts,show N-2=0 by omega,check,bill,invoice]
  · have he : N-2+2=N := by omega
    have h₀ := minimal (x:=x) (k:=k) (n:=N-2) (m:=m)
    unfold Realizes at h₀
    rw [he,check_uniform x k] at h₀
    simpa [accepts,Possible] using h₀.symm

theorem stop_iff : stop x N m=some k ↔ Possible x k N m ∧ ¬Possible x (!k) N m := by
  rw [←accepts_iff,←accepts_iff,stop]
  cases k <;> cases ht : accepts x true N m <;> cases hf : accepts x false N m <;>
    simp [ht,hf]

theorem no_short (x : Nat → Bool) (m : Nat) (h : N≤2) : stop x N m=none := by
  rw [stop,(accepts_iff.mpr (short x true m h)),(accepts_iff.mpr (short x false m h))]
  rfl

theorem Possible.limit (h : Possible x k N m) (hu : n≤N) : Possible x k n m := by
  obtain ⟨a,ha,hk,he⟩ := h
  exact ⟨a,ha,hk,he.limit hu⟩

theorem Same.possible_iff (h : Same x y N) : Possible x k N m ↔ Possible y k N m := by
  constructor <;> rintro ⟨a,ha,hk,he⟩
  · exact ⟨a,ha,hk,fun i hi => (he i hi).trans (h i hi)⟩
  · exact ⟨a,ha,hk,fun i hi => (he i hi).trans (h i hi).symm⟩

theorem possible_self (h : Light s m) (N : Nat) : Possible (signal s) (key s) N m :=
  ⟨s,h,rfl,fun _ _ => rfl⟩

theorem optimal (h : Light s m) (N : Nat) :
    stop (signal s) N m=some (key s) ↔
      ∀ b : State, Light b m → Same (signal b) (signal s) N → key b=key s := by
  rw [stop_iff]
  constructor
  · rintro ⟨_,hn⟩ b hb he
    apply Classical.byContradiction
    intro hne
    exact hn ⟨b,hb,by revert hne; cases key s <;> cases key b <;> decide,he⟩
  · refine fun hh => ⟨possible_self h N,?_⟩
    rintro ⟨b,hb,hk,he⟩
    rw [hh b hb he] at hk
    simp at hk

theorem exact_stop (h : Light s m) (n : Nat) :
    stop (signal s) (n+2) m=some (key s) ↔ m<bill (guess (signal s) (!key s)) n := by
  rw [stop_iff,and_iff_right (possible_self h (n+2))]
  change ¬Realizes _ _ n _ ↔ _
  rw [minimal,check_uniform, and_iff_right (valid_signal s n),Nat.not_le]

theorem stops (h : Light s m) :
    ∃ N, ∀ j, N≤j → stop (signal s) j m=some (key s) := by
  obtain ⟨N,hN⟩ := false_cost h.finite m
  exact ⟨N+2,fun j hj => by
    have hh := (exact_stop h (j-2)).mpr (hN _ (by omega))
    rwa [show j-2+2=j by omega] at hh⟩

def pad (bits : List Bool) (i : Nat) := bits[i]?.getD false

def identify (bits : List Bool) (m : Nat) := stop (pad bits) bits.length m

theorem identify_iff {bits : List Bool} :
    identify bits m=some k ↔
      (∃ a : State, Light a m ∧ key a=k ∧ Same (signal a) (pad bits) bits.length) ∧
      ¬∃ b : State, Light b m ∧ key b= !k ∧ Same (signal b) (pad bits) bits.length :=
  stop_iff

theorem Same.stop_eq (h : Same x y N) (m : Nat) : stop x N m=stop y N m := by
  have ha (k : Bool) : accepts x k N m=accepts y k N m := by
    have hh : accepts x k N m=true ↔ accepts y k N m=true := by
      rw [accepts_iff,accepts_iff]
      exact h.possible_iff
    revert hh
    cases accepts x k N m <;> cases accepts y k N m <;> decide
  rw [stop,stop,ha true,ha false]

def sample (x : Nat → Bool) (N : Nat) := List.ofFn fun i : Fin N => x i

theorem sample_works (x : Nat → Bool) (N : Nat) : Same (pad (sample x N)) x N := by
  intro i hi
  simp [pad,sample,hi]

theorem identify_sample (x : Nat → Bool) (N m : Nat) :
    identify (sample x N) m=stop x N m := by
  rw [identify,show (sample x N).length=N from List.length_ofFn,(sample_works x N).stop_eq]

def predict (bits : List Bool) := estimate (pad bits) (bits.length-2)

theorem predict_sample (x : Nat → Bool) (n : Nat) :
    predict (sample x (n+2))=estimate x n := by
  rw [predict,show (sample x (n+2)).length=n+2 from List.length_ofFn,
    Nat.add_sub_cancel,(sample_works x (n+2)).estimate_eq]

end LangtonsAnt.Ripple

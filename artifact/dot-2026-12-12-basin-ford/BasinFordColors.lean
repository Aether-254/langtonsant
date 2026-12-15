import BasinFordOnto

/-!
# Color rigidity at minimum discovery cost

Pair consecutive queries from a horizontal entry. Each pair contains
one black and one white read, and none of the sites repeat on the
exact translating suffix. The phase offset is chosen only for this
count; the conclusion transfers to the original gain.
-/
namespace LangtonsAnt.Basin.Ford
open Ripple.Fibre Spray

variable {s : State} {P t i T K C : Nat} {v : Point}

theorem leave (s : State) (i : Nat) : (run s (i+2)).dir=
    turn (readColor s (i+1)) (turn (readColor s i) (run s i).dir) := by
  rfl

theorem Forward.opposite (hf : Forward s t) (k : Nat) :
    readColor s (t+2*k)≠readColor s (t+2*k+1) := by
  have hx := (hf (k+1)).1
  rw [show t+2*(k+1)=t+2*k+2 by omega,leave,(hf k).1] at hx
  intro h
  rw [h] at hx
  cases hc : readColor s (t+2*k+1) <;> rw [hc] at hx <;> contradiction

theorem count (w : Nat → Bool) (h : ∀ k, w (2*k)≠w (2*k+1)) (n : Nat) :
    ((List.range (2*n)).filter w).length=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hx := h n
    rw [Nat.mul_succ,List.range_succ,List.range_succ,List.filter_append,List.filter_append,
      List.length_append,List.length_append,ih]
    cases ha : w (2*n) <;> cases hb : w (2*n+1) <;> simp [ha,hb] at hx ⊢

theorem full (h : HighwayFrom s 0 P v) (hp : 0<P) (hf : ∀ i, Fresh s i) :
    rankZeroReps P (readColor s)=List.range P := by
  apply List.filter_eq_self.mpr
  intro i hi
  exact decide_eq_true ((block_fresh h hp (K:=2*P) (Nat.le_refl _) (List.mem_range.mp hi)).mp (hf _))

theorem shifted (hf : ∀ i, Fresh s i) (t : Nat) (i : Nat) : Fresh (run s t) i := by
  intro j hj he
  rw [←run_add,←run_add] at he
  exact hf _ _ (Nat.add_lt_add_left hj t) he

theorem paired (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K)
    (he : K≤2*peak v) :
    ∃ t, ∀ k : Nat, readColor (run s (T+t)) (2*k)≠readColor (run s (T+t)) (2*k+1) := by
  obtain ⟨t,hf⟩ := forward h hp hk he
  refine ⟨t,fun k => ?_⟩
  have hh := hf.opposite k
  rw [course_word] at hh
  rw [run_add]
  simpa only [readColor,run_add,Nat.add_assoc] using hh

theorem color_gain (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K)
    (he : K≤2*peak v) (hc : Grows (initiallyBlack s) P C) :
    C=peak v := by
  obtain ⟨t,ht⟩ := paired h hp hk he
  have hs : HighwayFrom s (T+t) P v := fun i hi => h i (by omega)
  have hf : ∀ i, Fresh (run s (T+t)) i := by
    rw [run_add]
    exact shifted (injective h hp hk he) t
  have hp' := (stride_iff h hp).mp (straight h hp hk he)
  rw [←Tier.identify hs hp hc,dark,full (onset hs) hp hf,hp']
  exact count _ ht _

theorem saturation (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K)
    (he : K≤2*peak v) :
    Screen.q s T P v=peak v ∧ (dark P (readColor (run s T))).length=peak v := by
  have ha := (Screen.layers h hp hk).2.1
  have hb := Screen.q_le s T P v
  exact ⟨by omega,color_gain h hp hk he (black_growth h hp)⟩

end LangtonsAnt.Basin.Ford

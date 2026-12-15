import RippleMinimal
import RippleTail

/-!
# Necessary and sufficient infinite criterion, and estimation in the limit

With no prior support bound, compare the two costs and take the
cheaper key. This estimate stabilizes on every finite board. It does
not tell us when it has stabilized. With a known budget, an invoice
strictly exceeding that budget excludes its key permanently.
-/
namespace LangtonsAnt.Ripple

variable {w x : Nat → Bool} {k : Bool} {m n : Nat} {s : State}

theorem invoice_next (w : Nat → Bool) (n : Nat) :
    invoice w n=invoice w (n+1) ∨ bill w n<bill w (n+1) := by
  unfold bill
  rw [invoice]
  split
  · exact .inl rfl
  · split
    · exact .inr (Nat.lt_succ_self _)
    · exact .inl rfl

theorem bill_mono (w : Nat → Bool) (h : m≤n) : bill w m ≤ bill w n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    apply Nat.le_trans ih
    rcases invoice_next w n with he|he
    · exact Nat.le_of_eq (congrArg List.length he)
    · exact Nat.le_of_lt he

theorem flat {i : Nat} (h : ∀ n, bill w n ≤ bill w i) {n : Nat} (hn : i≤n) :
    invoice w n=invoice w i := by
  induction hn with
  | refl => rfl
  | @step n hi ih =>
    rcases invoice_next w n with he|he
    · exact he.symm.trans ih
    · have h₁ := bill_mono w hi
      have h₂ := h (n+1)
      omega

theorem stabilizes (hb : ∀ n, bill w n≤m) : ∃ i, ∀ n, i≤n → invoice w n=invoice w i := by
  suffices aux : ∀ d i, m ≤ bill w i+d → ∃ j, ∀ n, j≤n → invoice w n=invoice w j by
    exact aux m 0 (by omega)
  intro d
  induction d with
  | zero =>
    intro i hi
    exact ⟨i,fun _ hn => flat (fun t => Nat.le_trans (hb t) (by omega)) hn⟩
  | succ d ih =>
    intro i hi
    by_cases ex : ∃ j, bill w i < bill w j
    · obtain ⟨j,hj⟩ := ex
      exact ih j (by omega)
    · exact ⟨i,fun _ hn => flat (fun t => Nat.le_of_not_lt (fun ht => ex ⟨t,ht⟩)) hn⟩

def Valid (x : Nat → Bool) := ∀ n, check x false n=true

theorem valid_signal (s : State) : Valid (signal s) :=
  fun _ => realizable.mp ⟨s,fun _ _ => rfl⟩

theorem finite_exact :
    (∃ a : State, Light a m ∧ key a=k ∧ signal a=x) ↔
      Valid x ∧ ∀ n, bill (guess x k) n≤m := by
  constructor
  · rintro ⟨a,ha,rfl,rfl⟩
    exact ⟨valid_signal a,bill_le ha⟩
  · rintro ⟨hv,hb⟩
    obtain ⟨N,hN⟩ := stabilizes hb
    obtain ⟨L,hl,hL⟩ := build_light x k N
    refine ⟨build x k N,⟨L,Nat.le_trans hl (hb N),hL⟩,(build_frame x k N).2.2,?_⟩
    funext i
    let j := i+N
    have hc : check x k j=true := by rw [check_uniform]; exact hv j
    have he : build x k j=build x k N := by rw [build,build,hN j (by omega)]
    exact he ▸ passes hc i (by omega)

theorem false_cost (h : FiniteSupport s.board) (m : Nat) :
    ∃ N, ∀ n, N≤n → m < bill (guess (signal s) (!key s)) n := by
  let w := guess (signal s) (!key s)
  have ex : ∃ n, m < bill w n := by
    apply Classical.byContradiction
    intro neg
    have hb : ∀ n, bill w n≤m := fun n => Nat.le_of_not_lt (fun ht => neg ⟨n,ht⟩)
    obtain ⟨b,hb',hk,he⟩ := (finite_exact (m:=m) (x:=signal s) (k:= !key s)).mpr
      ⟨valid_signal s,hb⟩
    have hp := (trace_key (U:=0) (V:=0) hb'.finite h (by rw [he];simp)).1
    rw [hp] at hk
    simp at hk
  obtain ⟨N,hN⟩ := ex
  exact ⟨N,fun _ hn => Nat.lt_of_lt_of_le hN (bill_mono w hn)⟩

theorem cheaper (h : bill (guess x k) n < bill (guess x (!k)) n) :
    estimate x n=k := by
  apply by_majority
  rw [← split_bill (opposite_guess x k)]
  omega

theorem eventually_key (h : FiniteSupport s.board) :
    ∃ N, ∀ n, N≤n → estimate (signal s) n=key s := by
  obtain ⟨L,hL⟩ := h
  have hs : Light s L.length := ⟨_,Nat.le_refl _,hL⟩
  obtain ⟨N,hN⟩ := false_cost hs.finite L.length
  exact ⟨N,fun _ hn => cheaper (Nat.lt_of_le_of_lt (bill_le hs _) (hN _ hn))⟩

theorem eventually_all (h : FiniteSupport s.board) :
    ∃ N, ∀ n, N≤n → ∀ i, guess (signal s) (estimate (signal s) n) i=readColor s (i+1) := by
  obtain ⟨N,hN⟩ := eventually_key h
  exact ⟨N,fun n hn i => by rw [hN n hn,guess,delta,Ripple.read]⟩

end LangtonsAnt.Ripple

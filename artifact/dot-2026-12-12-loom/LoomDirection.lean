import LoomBand

/-!
# Two-ended escape

A uniform bound on crossings of each individual cut determines a
permanent side of that cut. The linear range estimate rules out
choosing permanent sides that trap the walk between two levels.
-/
namespace LangtonsAnt.Loom

theorem crossings_add (s : State) (Z : Int) (n m : Nat) :
    crossings Z s (n+m) = crossings Z s n + crossings Z (run s n) m := by
  induction n generalizing s with
  | zero => simp [crossings]
  | succ n ih =>
    rw [Nat.succ_add,crossings,crossings,ih,Nat.add_assoc]
    rw [show n+1 = 1+n by omega,run_add] <;> rfl

theorem crossings_succ (s : State) (Z : Int) (n : Nat) :
    crossings Z s (n+1) = crossings Z s n + if Across Z (run s n) then 1 else 0 := by
  rw [crossings_add,crossings,crossings,Nat.add_zero]

theorem peak {f : Nat → Nat} {K : Nat} (h : ∀ n, f n ≤ K) :
    ∃ T, ∀ n, f n ≤ f T := by
  induction K with
  | zero => exact ⟨0,fun n => by have := h n;omega⟩
  | succ K ih =>
    by_cases hx : ∃ n, f n = K+1
    · obtain ⟨n,hn⟩ := hx
      exact ⟨n,fun k => by rw [hn];exact h k⟩
    · exact ih (fun n => by
        have hn : f n ≠ K+1 := fun e => hx ⟨n,e⟩
        have := h n
        omega)

def Forever (s : State) (L : Int) := ∀ n, Within L (run s n).pos.1

theorem final_side {s : State} {L : Int} (h : Forever s L) (Z : Int) :
    (∃ T, ∀ n, T ≤ n → (run s n).pos.2 < Z) ∨
    (∃ T, ∀ n, T ≤ n → Z ≤ (run s n).pos.2) := by
  obtain ⟨T,hT⟩ := peak (f:=crossings Z s) (K:=21)
    (fun n => twenty_one (s:=s) (L:=L) (n:=n) (fun k _ => h k) Z)
  have stable : ∀ n, T ≤ n → ((run s n).pos.2 < Z ↔ (run s T).pos.2 < Z) := by
    intro n hn
    induction hn with
    | refl => exact Iff.rfl
    | @step n hn ih =>
      have hh := hT (n+1)
      rw [crossings_succ] at hh
      have hm : crossings Z s T ≤ crossings Z s n := by
        conv => rhs;rw [← Nat.add_sub_of_le hn,crossings_add]
        omega
      have ha : ¬ Across Z (run s n) := by intro ha;rw [ite_eq_left ha] at hh;omega
      unfold Across at ha
      rw [run_succ]
      omega
  by_cases he : (run s T).pos.2 < Z
  · exact Or.inl ⟨T,fun n hn => (stable n hn).mpr he⟩
  · exact Or.inr ⟨T,fun n hn => by have := stable n hn;omega⟩

theorem no_tail_band {s : State} {L : Int} (h : Forever s L) (A B : Int)
    (ha : ∃ T, ∀ n, T ≤ n → A ≤ (run s n).pos.2)
    (hb : ∃ U, ∀ n, U ≤ n → (run s n).pos.2 < B) : False := by
  obtain ⟨T,hT⟩ := ha
  obtain ⟨U,hU⟩ := hb
  let m := (B-A).toNat
  have hw : Strip L (run s (T+U)) (42*m+2) := by
    intro k _
    rw [← run_add]
    exact h _
  have hx := band (A:=A) (m:=m) hw (by
    intro k _
    rw [← run_add]
    have := hT (T+U+k) (by omega)
    have := hU (T+U+k) (by omega)
    unfold m
    omega)
  omega

/-- On any board, a walk staying in four adjacent columns tends
to one vertical end of the strip. No finite-support assumption. -/
theorem escape {s : State} {L : Int} (h : Forever s L) :
    (∀ B : Int, ∃ T, ∀ n, T ≤ n → (run s n).pos.2 < B) ∨
    (∀ A : Int, ∃ T, ∀ n, T ≤ n → A < (run s n).pos.2) := by
  rcases final_side h 0 with h₀|h₀
  · left
    intro B
    rcases final_side h B with hb|hb
    · exact hb
    · exact (no_tail_band h B 0 hb h₀).elim
  · right
    intro A
    rcases final_side h (A+1) with ha|ha
    · exact (no_tail_band h 0 (A+1) h₀ ha).elim
    · obtain ⟨T,hT⟩ := ha
      exact ⟨T,fun n hn => by have := hT n hn;omega⟩

end LangtonsAnt.Loom

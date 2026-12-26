import JointMessageRun
/-
Pairs of joints at free distances, part 3: the finite comparisons between the board after a block of laps and the first
board of the next block (they are carried out in `JointMessageCompare`). Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
namespace JointMessage
open Langton hiding bd Rel bd_out
open JointChain

/-- inserted periods kept in the comparison: after `E` with more pairs, after `W`, after the last `E`, after `Z` -/
def KE : Par := ⟨16, 8, 32, 0, 16⟩
def KW : Par := ⟨2, 1, 4, 0, 2⟩
def KA : Par := ⟨16, 8, 32, 16, 0⟩
def KZ : Par := ⟨2, 1, 4, 2, 0⟩

/-- one square; the window of a pair in row `r0` is left out in the columns from -77 on, see `entb` -/
def cellM (D N D' N' : Nat) (r0 lx ly rx ry : Int) : Bool :=
  bd D' rx ry || ((decide (-77 ≤ lx) && (decide (r0 - 2 ≤ ly) && decide (ly < r0 + 42))) || (!bd D lx ly && (bd N lx ly == bd N' rx ry)))
/-- 26 columns -/
def cmpM (D N D' N' : Nat) (r0 : Int) (ly : Int → Int) (F' : Fam) (K0 : Par) (s : Int) (i : Nat) : Bool :=
  (List.range 672).all fun v => (List.range 26).all fun u =>
    cellM D N D' N' r0 ((26 * i + u : Nat) - 248) (ly ((v : Int) - 208)) (GX F' K0 ((26 * i + u : Nat) - 248 + s)) (GY F' K0 ((v : Int) - 208 + s))
theorem cmpM_spec {D N D' N' : Nat} {r0 : Int} {ly : Int → Int} {F' : Fam} {K0 : Par} {s : Int}
    (h : ∀ i, i < 16 → cmpM D N D' N' r0 ly F' K0 s i = true)
    (o1 : ∀ a, ¬ (-248 ≤ a ∧ a < 168) → ¬ (-184 ≤ GX F' K0 (a + s) ∧ GX F' K0 (a + s) < 104))
    (o2 : ∀ b, ¬ (-208 ≤ b ∧ b < 464) → ¬ (-144 ≤ ly b ∧ ly b < 336) ∧ ¬ (-144 ≤ GY F' K0 (b + s) ∧ GY F' K0 (b + s) < 336))
    (a b : Int) : cellM D N D' N' r0 a (ly b) (GX F' K0 (a + s)) (GY F' K0 (b + s)) = true := by
  by_cases hw : (-248 ≤ a ∧ a < 168) ∧ (-208 ≤ b ∧ b < 464)
  · have h0 := h ((a + 248).toNat / 26) (by omega)
    have h1 := List.all_eq_true.1 h0 (b + 208).toNat (List.mem_range.2 (by omega))
    have h2 := List.all_eq_true.1 h1 ((a + 248).toNat % 26) (List.mem_range.2 (by omega))
    rwa [show ((26 * ((a + 248).toNat / 26) + (a + 248).toNat % 26 : Nat) : Int) - 248 = a by omega,
      show (((b + 208).toNat : Nat) : Int) - 208 = b by omega] at h2
  · have e : ¬ InW a (ly b) ∧ ¬ InW (GX F' K0 (a + s)) (GY F' K0 (b + s)) := by
      unfold InW
      by_cases ha : -248 ≤ a ∧ a < 168
      · have := o2 b (fun hb => hw ⟨ha, hb⟩); omega
      · have := o1 a ha; omega
    simp [cellM, bd_out e.1, bd_out e.2]

/-- the comparison without a window -/
def cell0 (D N D' N' : Nat) (lx ly rx ry : Int) : Bool := bd D' rx ry || (!bd D lx ly && (bd N lx ly == bd N' rx ry))
theorem cell0_of {D N D' N' : Nat} {r0 lx ly rx ry : Int} (h : cellM D N D' N' r0 lx ly rx ry = true)
    (hg : ¬ (-77 ≤ lx ∧ r0 - 2 ≤ ly ∧ ly < r0 + 42)) : cell0 D N D' N' lx ly rx ry = true := by
  have : (decide (-77 ≤ lx) && (decide (r0 - 2 ≤ ly) && decide (ly < r0 + 42))) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hg h
  rw [cellM, this, Bool.false_or] at h; exact h
theorem cmp0_spec {D N D' N' : Nat} {ly : Int → Int} {F' : Fam} {K0 : Par} {s : Int}
    (h : ∀ i, i < 16 → cmpM D N D' N' 10000 ly F' K0 s i = true)
    (o1 : ∀ a, ¬ (-248 ≤ a ∧ a < 168) → ¬ (-184 ≤ GX F' K0 (a + s) ∧ GX F' K0 (a + s) < 104))
    (o2 : ∀ b, ¬ (-208 ≤ b ∧ b < 464) → ¬ (-144 ≤ ly b ∧ ly b < 336) ∧ ¬ (-144 ≤ GY F' K0 (b + s) ∧ GY F' K0 (b + s) < 336))
    (o3 : ∀ b, ly b ≤ b) (a b : Int) : cell0 D N D' N' a (ly b) (GX F' K0 (a + s)) (GY F' K0 (b + s)) = true := by
  by_cases hb : b < 464
  · exact cell0_of (cmpM_spec h o1 o2 a b) (by have := o3 b; omega)
  · have := o2 b (by omega)
    rw [cell0, bd_out (by unfold InW; omega), bd_out (by unfold InW; omega), bd_out (by unfold InW; omega), bd_out (by unfold InW; omega)]; rfl

/-- a pair that comes to row 22 has the pattern of the base board of `E` -/
def entb (D' N' CN : Nat) : Bool := (List.range 44).all fun v : Nat => (List.range 190).all fun u : Nat =>
  bd D' ((u : Int) - 77) ((v : Int) - 2 + 22) || (bd N' ((u : Int) - 77) ((v : Int) - 2 + 22) == (Cb CN ((u : Int) - 77) ((v : Int) - 2) || Ex ((u : Int) - 77 - 22) ((v : Int) - 2)))
theorem entb_spec {D' N' CN : Nat} (h : entb D' N' CN = true) (a v : Int) (ha : -77 ≤ a) (h1 : -2 ≤ v) (h2 : v < 42)
    (hd : bd D' a (v + 22) = false) : bd N' a (v + 22) = (Cb CN a v || Ex (a - 22) v) := by
  by_cases hb : a < 113
  · have h3 := List.all_eq_true.1 h (v + 2).toNat (List.mem_range.2 (by omega))
    have h4 := List.all_eq_true.1 h3 (a + 77).toNat (List.mem_range.2 (by omega))
    simp only [show (((a + 77).toNat : Nat) : Int) - 77 = a by omega, show (((v + 2).toNat : Nat) : Int) - 2 = v by omega,
      hd, Bool.false_or, beq_iff_eq] at h4
    exact h4
  · have e : Ex (a - 22) v = false := by rw [Bool.eq_false_iff]; intro h; have := Ex_spec h; omega
    rw [Cb, bd_out (by unfold InW; omega), bd_out (by unfold InW; omega), e]; rfl
end JointMessage

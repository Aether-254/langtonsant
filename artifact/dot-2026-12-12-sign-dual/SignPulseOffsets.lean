import SignPulseSpacing

/-!
# Exact bad offsets and adjacent ambiguous inputs

For each bad spacing the displayed `origin` and its successor
are distinct phases giving identical pairs of observations.
-/

namespace LangtonsAnt.SignTrace.Pulse.Decode

def Bad (q : Nat) : Prop :=
  q≤1 ∨ (9≤q ∧ q≤10) ∨ (18≤q ∧ q≤20) ∨
  (84≤q ∧ q≤86) ∨ (94≤q ∧ q≤95) ∨ q=103

instance (q : Nat) : Decidable (Bad q) := by unfold Bad;infer_instance

def origin (q : Nat) :=
  if q≤1 then 14 else if q≤10 then 24 else if q≤19 then 15
  else if q≤20 then 14 else if q≤85 then 34 else if q≤86 then 33
  else if q≤95 then 24 else 34

def PairEq (g a b : Nat) : Prop := lag a=lag b ∧ lag (a+g)=lag (b+g)

variable {g a b : Nat}

theorem pair_mod : PairEq g (a%104) (b%104) ↔ PairEq g a b := by
  have shift (n : Nat) : lag (n%104+g)=lag (n+g) := by
    unfold lag
    rw [show (n%104+g)%104=(n+g)%104 by omega]
  rw [PairEq,mod_lag,mod_lag,shift,shift,PairEq]

theorem adjacent_pair (i g : Nat) :
    PairEq g i (i+1) ↔ Flat (i%104) ∧ Flat ((i+g)%104) := by
  rw [PairEq,show i+1+g=i+g+1 by omega,eq_comm (a:=lag i),
    eq_comm (a:=lag (i+g)),adjacent,adjacent]

theorem clash (h : Bad (g%104)) :
    origin (g%104)+1<104 ∧ PairEq g (origin (g%104)) (origin (g%104)+1) := by
  rw [adjacent_pair]
  unfold origin Bad Flat at *
  repeat' first | omega | split

theorem spacing (g : Nat) : Separates g ↔ ¬Bad (g%104) := by
  constructor
  · intro hs hh
    obtain ⟨hi,he⟩ := clash hh
    have := hs _ _ he.1 he.2
    omega
  intro hh
  apply dual.mpr
  rintro ⟨i,hi,hg⟩
  apply hh
  unfold Flat at hi hg
  unfold Bad
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> omega

theorem minimum_spacing : ¬Separates 0 ∧ ¬Separates 1 ∧ Separates 2 := by
  rw [spacing,spacing,spacing]
  decide

end LangtonsAnt.SignTrace.Pulse.Decode

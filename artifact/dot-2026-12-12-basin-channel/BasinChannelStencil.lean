import BasinChannelMask

/-!
# Seed and optional split at the opposite endpoint

The four compulsory lower contacts are known on the full orbit,
not necessarily in a prefix. A certificate can treat both endpoint
cases together, or decide them separately and use either the upper
contacts or the absence of that endpoint in both columns.
-/
namespace LangtonsAnt.Basin.Cape.Channel
open Grid Cone

inductive Mode where
  | plain
  | high
  | low

def Active (s : State) (q : Bool) (X y : Int) : Mode → Prop
  | .plain => True
  | .high => At s q X (y+9)
  | .low => ¬At s q X (y+9)

def rank (q : Bool) (k : Int) := if q then 9-k else k

def both (u : Nat) (q : Bool) (k : Int) :=
  fill (fill u (0,rank q k)) (1,rank q k)

def seed (q : Bool) (m : Mode) : Nat :=
  let v := both (both 0 q 0) q 1
  match m with
  | .high => both (both v q 8) q 9
  | _ => v

def missing (q : Bool) (m : Mode) (p : Point) :=
  match m with
  | .low => decide ((p.1=0 ∨ p.1=1) ∧ p.2=rank q 9)
  | _ => false

variable {s : State} {q : Bool} {X y k : Int} {m : Mode} {p : Point} {u : Nat}

theorem shifted (q : Bool) (y k : Int) : base 9 q y+rank q k=sign q (y+k) := by
  cases q <;> simp [base,rank,sign] <;> omega

theorem Proven.both (h : Proven s X (base 9 q y) u) (hk : 0≤k ∧ k≤9)
    (h₀ : At s q X (y+k)) (h₁ : At s q (X+1) (y+k)) :
    Proven s X (base 9 q y) (Channel.both u q k) := by
  apply h.fill (p:=(0,rank q k)) (by cases q <;> simp [sheet,rank] <;> omega)
    (by simp only [Int.add_zero,shifted];exact h₀) |>.fill
  · cases q <;> simp [sheet,rank] <;> omega
  simp only [shifted];exact h₁

theorem initial_seen (e : Single s q X y) (h : Tight s) (a : Active s q X y m) :
    Proven s X (base 9 q y) (seed q m) := by
  have h₀ := (Proven.empty s X (base 9 q y)).both (k:=0) (by omega)
    (by rw [Int.add_zero];exact e.low) (by rw [Int.add_zero];exact e.flank)
  have h₁ := h₀.both (k:=1) (by omega) e.lower.1 e.lower.2
  cases m with
  | plain | low => exact h₁
  | high =>
    obtain ⟨hu,hv,hw⟩ := e.upper h a
    exact (h₁.both (k:=8) (by omega) hv hw).both (k:=9) (by omega) a hu

theorem missing.reject (e : Single s q X y) (h : Tight s) (a : Active s q X y m)
    (hs : Seen s (X+p.1) (base 9 q y+p.2)) (hm : missing q m p=true) : False := by
  cases m
  · contradiction
  · contradiction
  simp only [missing,decide_eq_true_eq] at hm
  rw [hm.2,shifted] at hs
  rcases hm.1 with h₀|h₁
  · rw [h₀,Int.add_zero] at hs;exact a hs
  rw [h₁] at hs;exact a ((e.mirror h).mpr hs)

end LangtonsAnt.Basin.Cape.Channel

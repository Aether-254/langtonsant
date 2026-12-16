import BasinFloodDrop

/-!
# Two-column debits

One exact vertical nine-gap in column c can be used at endpoints
c−11 through c. Allocate six units per pair, rounding the number of
exposed endpoints up before c. A debit from t to t−2 always sees
six units when t≤c<t+12, including the first endpoint. The capped
total for a fixed c is 36, independent of all choices of witnesses.
-/
namespace LangtonsAnt.Basin.Flood

def allot (c t : Int) : Int := 6*min 6 (max 0 ((t+13-c)/2))

def due : List Int → Int → Int
  | [],_ => 0
  | c::cs,t => allot c t + due cs t

variable {c x t : Int} {W : List Int}

theorem allot_bounds (c t : Int) : 0≤allot c t ∧ allot c t≤36 := by
  unfold allot
  omega

theorem allot_mono (c : Int) (hx : x≤t) : allot c x≤allot c t := by
  unfold allot
  omega

theorem allot_window (hl : t≤c) (hr : c<t+12) : allot c (t-2)+6≤allot c t := by
  unfold allot
  omega

theorem due_bounds (W : List Int) (t : Int) : 0≤due W t ∧ due W t≤36*W.length := by
  induction W with
  | nil => simp [due]
  | cons c cs ih =>
    have := allot_bounds c t
    rw [due,List.length_cons]
    omega

theorem due_mono (W : List Int) (hx : x≤t) : due W x≤due W t := by
  induction W with
  | nil => simp [due]
  | cons c cs ih =>
    have := allot_mono c hx
    simp only [due]
    omega

theorem due_window (hc : c∈W) (hl : t≤c) (hr : c<t+12) : due W (t-2)+6≤due W t := by
  induction W with
  | nil => contradiction
  | cons a cs ih =>
    simp only [due]
    rcases List.mem_cons.mp hc with h|h
    · subst a
      have := allot_window hl hr
      have := due_mono cs (by omega : t-2≤t)
      omega
    have := ih h
    have := allot_mono a (by omega : t-2≤t)
    omega

end LangtonsAnt.Basin.Flood

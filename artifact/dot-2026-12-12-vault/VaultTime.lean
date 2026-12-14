import Init

/-!
# Reusing a fixed difference clock without a global period cap

A finite set of active phases is drawn from an arbitrary period. A phase
is charged one tick if its successor is active, and four otherwise.
Taking weighted prefix counts preserves adjacent instants exactly and
keeps every gap of at least four at least four. Independently, the rank
of a lift among the *distinct* active lifts preserves unit changes.
Neither construction depends on the size of the inactive complement.
-/
namespace LangtonsAnt.RankPorts.Vault

def squeeze : List Int → Int → Nat
  | [], _ => 0
  | a::l, z => squeeze l z + if a ∈ l ∨ z ≤ a then 0 else 1

theorem squeeze_le (l : List Int) (z : Int) : squeeze l z ≤ l.length := by
  induction l with
  | nil => simp [squeeze]
  | cons a l ih => rw [squeeze,List.length_cons]; split <;> omega

theorem squeeze_mono (l : List Int) {x y : Int} (h : x ≤ y) :
    squeeze l x ≤ squeeze l y := by
  induction l with
  | nil => simp [squeeze]
  | cons a l ih =>
    by_cases ha : a ∈ l
    · simpa [squeeze,ha] using ih
    · simp only [squeeze,ha,false_or];split <;> split <;> omega

theorem squeeze_succ (l : List Int) (x : Int) :
    squeeze l (x+1) = squeeze l x + if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [squeeze]
  | cons a l ih =>
    simp only [squeeze,ih,List.mem_cons]
    by_cases ha : x = a
    · subst a
      by_cases hx : x ∈ l <;> simp [hx] <;> omega
    · by_cases hb : a ∈ l
      · simp [ha,hb]
      · simp only [ha,hb,false_or];split <;> split <;> split <;> omega

theorem squeeze_strict {l : List Int} {x y : Int} (hx : x ∈ l) (h : x < y) :
    squeeze l x < squeeze l y := by
  have := squeeze_mono l (show x+1 ≤ y by omega)
  rw [squeeze_succ,ite_eq_left hx] at this
  omega

theorem squeeze_step {l : List Int} {x y d : Int} (hx : x ∈ l) (hy : y ∈ l)
    (he : y = x+d) (hd : -1 ≤ d ∧ d ≤ 1) :
    (squeeze l y : Int) = squeeze l x+d := by
  rcases (show d = -1 ∨ d = 0 ∨ d = 1 by omega) with rfl|rfl|rfl
  · have := squeeze_succ l y
    rw [ite_eq_left hy,show y+1=x by omega] at this
    omega
  · rw [show y=x by omega]; omega
  · rw [he,squeeze_succ,ite_eq_left hx];omega

def bill (price : Nat → Nat) (l : List Nat) := (l.map price).sum

def tick (raw price : Nat → Nat) (l : List Nat) (x : Nat) :=
  bill (fun i => if raw i < x then price i else 0) l

variable {raw price : Nat → Nat} {l : List Nat}

theorem tick_le (raw price : Nat → Nat) (l : List Nat) (x : Nat) :
    tick raw price l x ≤ bill price l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [tick,bill,List.map_cons,List.sum_cons] at ih ⊢
    split <;> omega

theorem tick_mono (raw price : Nat → Nat) (l : List Nat) {x y : Nat} (h : x ≤ y) :
    tick raw price l x ≤ tick raw price l y := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [tick,bill,List.map_cons,List.sum_cons] at ih ⊢
    split <;> split <;> omega

theorem tick_step (price : Nat → Nat) (hl : l.Nodup)
    (hinj : ∀ i ∈ l, ∀ j ∈ l, raw i = raw j → i = j)
    {i : Nat} (hi : i ∈ l) :
    tick raw price l (raw i+1) = tick raw price l (raw i)+price i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hi with rfl|hi
    · have he : tick raw price l (raw i+1) = tick raw price l (raw i) := by
        have heq (j : Nat) (hj : j ∈ l) : raw i ≠ raw j :=
          fun h => ha ((hinj i List.mem_cons_self j (List.mem_cons_of_mem i hj) h).symm ▸ hj)
        unfold tick bill
        apply congrArg List.sum
        apply List.map_congr_left
        intro j hj
        have := heq j hj
        split <;> split <;> omega
      simp only [tick,bill,List.map_cons,List.sum_cons] at he ⊢
      rw [he];split <;> split <;> omega
    · have he : raw a ≠ raw i :=
        fun h => ha ((hinj a List.mem_cons_self i (List.mem_cons_of_mem a hi) h).symm ▸ hi)
      have hs := ih hl (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx)
        y (List.mem_cons_of_mem _ hy)) hi
      simp only [tick,bill,List.map_cons,List.sum_cons] at hs ⊢
      split <;> split <;> omega

theorem tick_gap (hl : l.Nodup)
    (hinj : ∀ i ∈ l, ∀ j ∈ l, raw i = raw j → i = j)
    (hs : ∀ i ∈ l, 4 ≤ price i ∨
      (price i = 1 ∧ ∃ j ∈ l, raw j = raw i+1))
    {i n y : Nat} (hi : i ∈ l) (hn : n ≤ 4) (hy : raw i+n ≤ y) :
    tick raw price l (raw i)+n ≤ tick raw price l y := by
  induction n generalizing i with
  | zero => exact tick_mono raw price l hy
  | succ n ih =>
    have ha := tick_step price hl hinj hi
    rcases hs i hi with h|⟨p,j,hj,hj'⟩
    · have := tick_mono raw price l (show raw i+1 ≤ y by omega)
      omega
    · have hh := ih hj (by omega) (by omega)
      rw [hj'] at hh
      omega

end LangtonsAnt.RankPorts.Vault

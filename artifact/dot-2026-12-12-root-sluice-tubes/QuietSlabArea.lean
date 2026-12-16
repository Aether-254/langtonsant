import QuietTubePrice

/-!
# Disjoint aggregation across arbitrary stripes of one axis

The list L is fixed for the area sum. Branches at distinct
coordinates are disjoint even if their charged time intervals
overlap. Only newly black points in the listed stripes count.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Tubes
open Loans (Fresh Cross)
open BoardTrace (coord)

def cells (b : Bool) (L : List Int) (xs : List Point) :=
  (xs.filter (fun p => decide (coord b p∈L))).length

def slab (s : State) (b : Bool) (L : List Int) (m : Nat) :=
  cells b L (newInk s m)

def weight (s : State) (b : Bool) (n : Nat) (L : List Int) :=
  (L.map (fun X => 8*Loans.depth s b X n+8)).sum

variable {s : State} {b : Bool} {X : Int} {L : List Int} {n a z K : Nat}

theorem disjoint (b : Bool) (h : X∉L) (xs : List Point) :
    cells b (X::L) xs=
      (xs.filter (fun p => decide (coord b p=X))).length + cells b L xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    unfold cells at *
    simp at ih
    by_cases hp : coord b p=X
    · simp [hp,h,ih] <;> omega
    by_cases ht : coord b p∈L <;> simp [hp,ht,ih] <;> omega

theorem split (s : State) (b : Bool) (h : X∉L) :
    slab s b (X::L) = fun m => stripe s b X m+slab s b L m := by
  funext m
  exact disjoint b h (newInk s m)

theorem ledger (hd : L.Nodup)
    (h : ∀ X∈L, Fresh s b X ∧ Cross s b X n ∧
      (a+2*Loans.depth s b X n+4≤n ∨ a=0) ∧ n+2*Loans.depth s b X n+6≤z) :
    weight s b n L≤area (slab s b L) a z := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons X L ih =>
    obtain ⟨hf,hc,ha,hz⟩ := h X (List.mem_cons_self ..)
    have hu := List.nodup_cons.mp hd
    have ht := ih hu.2 (fun Y hy => h Y (List.mem_cons_of_mem X hy))
    rw [split s b hu.1,add]
    exact Nat.add_le_add (time hf hc ha hz) ht

theorem window (hd : L.Nodup)
    (h : ∀ X∈L, Fresh s b X ∧ Cross s b X n ∧ Loans.depth s b X n≤K) :
    weight s b n L≤area (slab s b L) (n-(2*K+4)) (n+2*K+6) := by
  apply ledger hd
  intro X hx
  obtain ⟨hf,hc,hu⟩ := h X hx
  exact ⟨hf,hc,by omega,by omega⟩

theorem contained (s : State) (b : Bool) (L : List Int) (m : Nat) :
    slab s b L m≤(newInk s m).length := List.length_filter_le _ _

theorem support (f : FiniteState) (m : Nat) :
    (newInk f.toState m).length≤(f.run m).black.length := by
  apply (nodup _ _).length_le_of_subset
  intro p hp
  have hb := (member.mp hp).2
  rw [←f.toState_run] at hb
  exact of_decide_eq_true hb

theorem finite (f : FiniteState) (hd : L.Nodup)
    (h : ∀ X∈L, Fresh f.toState b X ∧ Cross f.toState b X n ∧
      Loans.depth f.toState b X n≤K) :
    weight f.toState b n L≤area (fun m => (f.run m).black.length) (n-(2*K+4)) (n+2*K+6) :=
  Nat.le_trans (window hd h)
    (compare (fun m => Nat.le_trans (contained _ _ _ m) (support f m)) _ _)

end LangtonsAnt.BlackCountBound.Sluice.Tubes

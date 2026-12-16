import QuietMixed

/-!
# Aggregation only on sites changed at the central snapshot

A single fixed set is chosen at n. At each snapshot of the
area sum, count its sites still differing from time zero.
This differs from reselecting every changed site each time.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.XorArea
open Loans (Cross)
open BoardTrace (coord)
open HueArea (count)
open Tubes (area)

def points (s : State) (b : Bool) (n : Nat) (L : List Int) :=
  (support s n).filter (fun p => decide (coord b p∈L))

def debt (s : State) (b : Bool) (n : Nat) (L : List Int) :=
  (L.map (fun X => mixed s b X n)).sum

def basic (s : State) (b : Bool) (n : Nat) (L : List Int) :=
  (L.map (fun X => 8*Loans.depth s b X n)).sum

variable {s : State} {b : Bool} {X : Int} {n a z K : Nat} {L : List Int}

theorem unique_points (s : State) (b : Bool) (n : Nat) (L : List Int) :
    (points s b n L).Nodup := (nodup s n).filter _

theorem commute (f g : Point → Bool) (xs : List Point) :
    (xs.filter f).filter g=(xs.filter g).filter f := by
  simp only [List.filter_filter,Bool.and_comm]

theorem partition (s : State) (b : Bool) (n : Nat) (h : X∉L) (f : Point → Bool) :
    ((points s b n (X::L)).filter f).length=
      ((bucket s b X n).filter f).length+((points s b n L).filter f).length := by
  unfold points bucket
  rw [commute _ f,commute _ f,commute _ f]
  exact Tubes.disjoint b h ((support s n).filter f)

theorem split (s : State) (b : Bool) (n : Nat) (h : X∉L) :
    count s (points s b n (X::L))=
      fun m => count s (bucket s b X n) m+count s (points s b n L) m := by
  funext m
  exact partition s b n h _

theorem debt_le (s : State) (b : Bool) (n : Nat) (hd : L.Nodup) (c : Bool) :
    debt s b n L≤(select c (points s b n L) s).length := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons X L ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    change mixed s b X n+debt s b n L≤_
    unfold select
    rw [partition s b n hn]
    exact Nat.add_le_add (mixed_le s b X n c) (ih ht)

theorem plain (hd : L.Nodup)
    (hc : ∀ X∈L, Cross s b X n ∧ Loans.depth s b X n≤K) :
    basic s b n L ≤ area (count s (points s b n L)) (n-2*K) (n+2*K+2) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons X L ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    obtain ⟨hx,hk⟩ := hc X (List.mem_cons_self ..)
    have hi := ih ht (fun Y hy => hc Y (List.mem_cons_of_mem X hy))
    rw [split s b n hn,Tubes.add]
    exact Nat.add_le_add (baseline hx (by omega) (by omega)) hi

theorem ledger (hd : L.Nodup)
    (hc : ∀ X∈L, Cross s b X n ∧ Loans.depth s b X n≤K) :
    Tubes.weight s b n L ≤
      area (count s (points s b n L)) (n-(2*K+4)) (n+2*K+6)+8*debt s b n L := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons X L ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    obtain ⟨hx,hk⟩ := hc X (List.mem_cons_self ..)
    have hi := ih ht (fun Y hy => hc Y (List.mem_cons_of_mem X hy))
    have hu := charge hx (a:=n-(2*K+4)) (z:=n+2*K+6) (by omega) (by omega)
    rw [split s b n hn,Tubes.add]
    change 8*Loans.depth s b X n+8+Tubes.weight s b n L≤
      _+8*(mixed s b X n+debt s b n L)
    omega

theorem full (s : State) (b : Bool) (n m : Nat) (L : List Int) :
    count s (points s b n L) m≤(support s m).length := by
  have ht : (HueArea.changes s (points s b n L) m).Nodup :=
    (unique_points _ _ _ _).filter _
  exact ht.length_le_of_subset
    (fun {_} hp => support_mem.mpr (HueArea.member.mp hp).2)

end LangtonsAnt.BlackCountBound.Sluice.XorArea

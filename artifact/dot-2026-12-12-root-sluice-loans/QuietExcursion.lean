import QuietLoanPrice

/-!
# Arbitrarily late, fully bracketed returns on one stripe

Under Pale, no old outstanding black write can persist
indefinitely. After a finite waiting time all outstanding writes
are later than a prescribed threshold. On each crossed stripe
of an unbounded signed coordinate this yields arbitrarily deep
excursions with *both* white and black endpoints late.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Loans
open Scars (Scar Pale)
open BoardTrace (coord Between)

def sign (up : Bool) (x : Int) := if up then x else -x
def axis (s : State) (b up : Bool) (n : Nat) := sign up (coord b (run s n).pos)

def High (s : State) (b up : Bool) := ∀ R : Int, ∃ n, R<axis s b up n
def Away (s : State) (b up : Bool) := ∀ R : Int, ∃ T, ∀ n≥T, R<axis s b up n

variable {s : State} {b up : Bool} {X : Int} {n i k j l W B : Nat}

theorem expires (h : Pale s) (A : Nat) :
    ∃ T, ∀ n≥T, ∀ i, Outstanding s n i → A<i := by
  have he : ∀ i∈List.range (A+1), ∃ m, i<m ∧ (run s m).board (run s i).pos=false :=
    fun i _ => h _ (i+1)
  obtain ⟨T,ht⟩ := Scars.uniform _ _ he
  refine ⟨T,?_⟩
  intro n hn i hi
  apply Classical.byContradiction
  intro hu
  obtain ⟨m,hm,hl,hc⟩ := ht i (List.mem_range.mpr (by omega))
  have hb := pending (s:=s) (n:=m) (i:=i)
    ⟨hl,hi.2.1,fun k hk hle => hi.2.2 _ hk (by omega)⟩
  rw [hb] at hc
  contradiction

theorem initial (s : State) (b up : Bool) (n : Nat) :
    axis s b up n≤axis s b up 0+(n:Int)+1 := by
  have ht := leg s b n
  unfold axis sign
  rw [run_zero]
  split <;> omega

theorem late (h : High s b up) (R : Int) (T : Nat) :
    ∃ n>T, R<axis s b up n := by
  obtain ⟨n,hn⟩ := h (max R (axis s b up 0+(T:Int)+1))
  have := initial s b up n
  exact ⟨n,by omega,by omega⟩

theorem crossed (hx : axis s b up 0<sign up X)
    (hn : sign up X<axis s b up n) : Cross s b X n := by
  unfold Cross Between
  unfold axis sign at hx hn
  rw [run_zero] at hx
  cases up <;> simp at hx hn <;> omega

theorem deep (hn : sign up X+(B:Int)<axis s b up n) : B<depth s b X n := by
  unfold depth
  unfold axis sign at hn
  split at hn <;> omega

theorem excursion (h : Pale s) (hu : High s b up)
    (hf : Fresh s b X) (hx : axis s b up 0<sign up X) (A B : Nat) :
    ∃ n i k j l, Returns s b X n i k j l ∧ A<i ∧ A<k ∧ B<depth s b X n := by
  obtain ⟨T,ht⟩ := expires h A
  obtain ⟨n,hn,hd⟩ := late hu (sign up X+(B:Int)) T
  have hc := crossed hx (by omega : sign up X<axis s b up n)
  obtain ⟨i,k,j,l,hr⟩ := returns h hf hc
  have hi := hr.first
  have hk := hr.second
  have hj := hi.2.1
  have hl := hk.2.1
  exact ⟨n,i,k,j,l,hr,
    ht n (by omega) i ⟨hi.1,hi.2.2.1,fun r hs ht => hi.2.2.2.2.2 r hs (by omega)⟩,
    ht n (by omega) k ⟨hk.1,hk.2.2.1,fun r hs ht => hk.2.2.2.2.2 r hs (by omega)⟩,
    deep hd⟩

theorem recurring (h : Pale s) (hu : High s b up)
    (hf : Fresh s b X) (hx : axis s b up 0<sign up X) (A W : Nat) :
    ∃ j l, Pair s b X j l ∧ A<j ∧ A<l ∧
      cacheMissBit s W j=true ∧ cacheMissBit s W l=true := by
  obtain ⟨n,i,k,j,l,hr,ht,_,hd⟩ := excursion h hu hf hx A W
  have := hr.first.1
  have := hr.first.2.1
  have := hr.second.2.1
  exact ⟨j,l,hr.later,by omega,by omega,both hr (by omega)⟩

end LangtonsAnt.BlackCountBound.Sluice.Loans

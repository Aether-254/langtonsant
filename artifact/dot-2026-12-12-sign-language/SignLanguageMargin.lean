import SignLanguageOften

/-!
# Charging missing and last-reaching black brackets

Use the same left margin a and cut n for every comparison. Changing
the right margin from b to c changes only the first-use horizon, not
the state at n−a to which the predicate is applied.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound
open BlackCountBound.Lexicon (count)

variable {s t : State} {M N T n a b : Nat} {w u : List Bool}

variable {l : List Nat} {c : Nat}

theorem shift_count (F : State → Prop) (K : Nat)
    (h : ∀ m : List Nat, m.Nodup → (∀ i∈m, F (run s i)) → m.length≤K)
    (hl : l.Nodup) (hh : ∀ n∈l, a≤n ∧ F (run s (n-a))) : l.length≤K := by
  let m := l.map (fun n => n-a)
  have hu : m.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hl
    intro i j hi hj hne he
    have hx := (hh _ hi).1
    have hy := (hh _ hj).1
    change i-a=j-a at he
    exact hne (by omega)
  have he : m.length=l.length := List.length_map _
  rw [←he]
  apply h m hu
  intro k hk
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hk
  exact (hh n hn).2

theorem time_cost (hm : ¬Moves s) (hd : Soon (run s T) N)
    (hl : l.Nodup) (hh : ∀ n∈l, T+N+a≤n ∧ ¬Wide s T a b n) :
    l.length≤count (a+b+1) := by
  apply shift_count (s:=s) (a:=a) (fun t => Soon t (a+b+1))
    _ (fun m hu => charge hu (before hm m)) hl
  intro n hn
  obtain ⟨ht,he⟩ := hh n hn
  exact ⟨by omega,(time_iff hd ht).mp he⟩

theorem reach_cost (hm : ¬Moves s) (hd : Soon (run s T) N)
    (h : b≤c) (hl : l.Nodup) (hh : ∀ n∈l, T+N+a≤n ∧ Wide s T a b n ∧ ¬Wide s T a c n) :
    l.length≤count (a+c+1)-count (a+b+1) := by
  apply shift_count (s:=s) (a:=a) (fun t => Slice t (a+b+1) (a+c+1))
    _ (fun m hu => slice_charge (N:=a+b+1) (M:=a+c+1) (by omega) hu (before hm m)) hl
  intro n hn
  obtain ⟨ht,he,hf⟩ := hh n hn
  exact ⟨by omega,(time_iff hd ht).mp hf,fun hx => (time_iff hd ht).mpr hx he⟩

def Latest (s : State) (T a b n : Nat) :=
  (∃ i, T≤i ∧ Span s n i (n+b) ∧ i+a<n) ∧ ¬Wide s T a b n

theorem latest : Latest s T a (b+1) n ↔ Wide s T a b n ∧ ¬Wide s T a (b+1) n := by
  constructor
  · rintro ⟨⟨i,ht,hh,hi⟩,hx⟩
    exact ⟨⟨_,_,ht,hh,hi,by omega⟩,hx⟩
  rintro ⟨⟨i,j,ht,hh,hi,hj⟩,hx⟩
  have hu : j≤n+(b+1) := Nat.le_of_not_gt fun hq => hx ⟨_,_,ht,hh,hi,hq⟩
  rw [show j=n+(b+1) by omega] at hh
  exact ⟨⟨_,ht,hh,hi⟩,hx⟩

theorem latest_cost (hm : ¬Moves s) (hd : Soon (run s T) N)
    (hl : l.Nodup) (hh : ∀ n∈l, T+N+a≤n ∧ Latest s T a (b+1) n) :
    l.length≤count (a+(b+1)+1)-count (a+b+1) :=
  reach_cost hm hd (Nat.le_succ _) hl fun n hn => ⟨(hh n hn).1,latest.mp (hh n hn).2⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Language

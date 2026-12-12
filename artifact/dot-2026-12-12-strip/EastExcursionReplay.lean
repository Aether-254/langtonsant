import LangtonsAnt

/-! Deterministic replay of complete east-side excursions from entry heights.
This module treats the finite signature separately from its existence. -/

namespace LangtonsAnt.EastExcursionReplay

def East (X : Int) (s : State) : Prop := X ≤ s.pos.1

def Boards (X : Int) (a b : Board) : Prop := ∀ p, X ≤ p.1 → a p = b p

theorem Boards.trans {X : Int} {a b c : Board} (h : Boards X a b) (h' : Boards X b c) :
    Boards X a c := fun p hp => (h p hp).trans (h' p hp)

theorem Boards.symm {X : Int} {a b : Board} (h : Boards X a b) : Boards X b a :=
  fun p hp => (h p hp).symm

def Agrees (X : Int) (s t : State) : Prop :=
  s.pos = t.pos ∧ s.dir = t.dir ∧ Boards X s.board t.board

theorem read_of_agrees {X : Int} {s t : State} (h : Agrees X s t) (hs : East X s) :
    s.board s.pos = t.board t.pos := by
  rw [← h.1]
  exact h.2.2 _ hs

theorem step_agrees {X : Int} {s t : State} (h : Agrees X s t) (hs : East X s) :
    Agrees X (step s) (step t) := by
  have hr := read_of_agrees h hs
  have ht : turn (s.board s.pos) s.dir = turn (t.board t.pos) t.dir := by rw [hr, h.2.1]
  exact ⟨by change move _ _ = move _ _; rw [ht, h.1], ht, fun p hp => by
    change flip s.board s.pos p = flip t.board t.pos p
    simp only [flip, h.1, h.2.2 p hp]⟩

theorem prefix_agrees {X : Int} {s t : State} (h : Agrees X s t) (n : Nat)
    (hs : ∀ j, j < n → East X (run s j)) : Agrees X (run s n) (run t n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_agrees (ih fun j hj => hs j (by omega)) (hs n (by omega))

theorem west_gap_preserves {X : Int} (s : State) (n : Nat)
    (h : ∀ j, j < n → ¬ East X (run s j)) : Boards X s.board (run s n).board := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro p hp
    have hn := h n (by omega)
    have hne : p ≠ (run s n).pos := by
      intro he
      apply hn
      change X ≤ (run s n).pos.1
      rwa [← he]
    change s.board p = flip (run s n).board (run s n).pos p
    rw [flip_other _ hne]
    exact ih (fun j hj => h j (by omega)) p hp

structure Exit (X : Int) (s : State) (n : Nat) : Prop where
  inside : ∀ j, j < n → East X (run s j)
  outside : ¬ East X (run s n)

theorem equal_exit {X : Int} {s t : State} {m n : Nat} (h : Agrees X s t)
    (hs : Exit X s m) (ht : Exit X t n) : m = n := by
  by_cases hmn : m < n
  · have hq := prefix_agrees h m hs.inside
    apply (hs.outside ?_).elim
    change X ≤ (run s m).pos.1
    rw [hq.1]
    exact ht.inside m hmn
  · by_cases hnm : n < m
    · have hq := prefix_agrees h n (fun j hj => hs.inside j (by omega))
      apply (ht.outside ?_).elim
      change X ≤ (run t n).pos.1
      rw [← hq.1]
      exact hs.inside n hnm
    · omega

def Entry (X h : Int) (a : Board) (s : State) : Prop :=
  s.pos = (X, h - X) ∧ s.dir = .east ∧ Boards X a s.board

theorem Entry.agrees {X h : Int} {a b : Board} {s t : State} (ha : Boards X a b)
    (hs : Entry X h a s) (ht : Entry X h b t) : Agrees X s t :=
  ⟨hs.1.trans ht.1.symm, hs.2.1.trans ht.2.1.symm,
    hs.2.2.symm.trans (ha.trans ht.2.2)⟩

/-- Complete right-side visits, ordered by their entry height. The intervening
west-gap dynamics are irrelevant to the east board (see west_gap_preserves).
The final visit stays east forever. -/
inductive Replay (X : Int) : Board → List Int → State → Prop
  | last {a h s} (entry : Entry X h a s) (stay : ∀ k, East X (run s k)) :
      Replay X a [h] s
  | more {a h h' hs s t n} (entry : Entry X h a s) (exit : Exit X s n)
      (tail : Replay X (run s n).board (h' :: hs) t) : Replay X a (h :: h' :: hs) t

/-- Equal fresh east boards and equal complete entry-height signatures
produce identical final east-side excursions. -/
theorem replay_agrees {X : Int} {a b : Board} {hs : List Int} {s t : State}
    (h : Boards X a b) (hs' : Replay X a hs s) (ht' : Replay X b hs t) :
    ∀ k, Agrees X (run s k) (run t k) := by
  induction hs' generalizing b t with
  | last entry stay =>
    cases ht' with
    | last ent _ => exact fun k => prefix_agrees (entry.agrees h ent) k fun j _ => stay j
  | more entry exit tail ih =>
    cases ht' with
    | more ent ext tail' =>
      have h0 := entry.agrees h ent
      have he := equal_exit h0 exit ext
      cases he
      exact ih ((prefix_agrees h0 _ exit.inside).2.2) tail'

#print axioms west_gap_preserves
#print axioms equal_exit
#print axioms replay_agrees

end LangtonsAnt.EastExcursionReplay

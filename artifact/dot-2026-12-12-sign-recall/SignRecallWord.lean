import SignTraceEdge

/-!
# Threshold readings of a word

Seen f j d is a single bit: has the symbol at j already occurred at
one of the previous d times? No prehistory before 0 is postulated.
A symbol never encountered before has age infinity, giving false at
every finite threshold.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Recall

open Bilateral Bilateral.Active

variable {α : Type} {f : Nat → α} {s : State} {P T U B W d e i j k n r : Nat}

def Seen (f : Nat → α) (j d : Nat) : Prop :=
  ∃ i, i<j ∧ j-i≤d ∧ f i=f j

structure Prev (f : Nat → α) (i j : Nat) : Prop where
  order : i<j
  same : f i=f j
  clear : ∀ k, i<k → k<j → f k≠f i

theorem empty (f : Nat → α) (j : Nat) : ¬Seen f j 0 := by
  rintro ⟨i,hi,hd,_⟩
  omega

theorem initial (f : Nat → α) (d : Nat) : ¬Seen f 0 d := by
  rintro ⟨i,hi,_⟩
  omega

theorem Seen.raise (h : Seen f j d) (hd : d≤e) : Seen f j e := by
  obtain ⟨i,hi,hh,he⟩ := h
  exact ⟨i,hi,Nat.le_trans hh hd,he⟩

theorem Seen.prev (h : Seen f j d) : ∃ i, Prev f i j ∧ j-i≤d := by
  induction d with
  | zero => exact False.elim (empty f j h)
  | succ d ih =>
    by_cases hx : Seen f j d
    · obtain ⟨i,hi,hd⟩ := ih hx
      exact ⟨i,hi,by omega⟩
    obtain ⟨i,hi,hd,he⟩ := h
    exact ⟨i,⟨hi,he,fun k h₁ h₂ hk => hx ⟨k,h₂,by omega,hk.trans he⟩⟩,hd⟩

theorem Prev.threshold (h : Prev f i j) : Seen f j d ↔ j-i≤d := by
  constructor
  · rintro ⟨k,hk,hd,he⟩
    by_cases hi : i<k
    · exact False.elim (h.clear _ hi hk (he.trans h.same.symm))
    omega
  exact fun hd => ⟨i,h.order,hd,h.same⟩

theorem at_gap (hi : i<j) :
    Prev f i j ↔ Seen f j (j-i) ∧ ¬Seen f j (j-i-1) := by
  constructor
  · intro h
    rw [h.threshold,h.threshold]
    omega
  rintro ⟨hh,hn⟩
  obtain ⟨k,hk,hd⟩ := hh.prev
  rw [hk.threshold] at hn
  rwa [show i=k by omega]

theorem Prev.transfer (h : Prev f i j)
    (h₁ : Seen f j (j-i) → Seen f (j+P) (j-i))
    (h₂ : Seen f (j+P) (j-i-1) → Seen f j (j-i-1)) :
    Prev f (i+P) (j+P) := by
  have hi := h.order
  obtain ⟨hp,hn⟩ := (at_gap hi).mp h
  rw [at_gap (by omega : i+P<j+P),show j+P-(i+P)=j-i by omega]
  exact ⟨h₁ hp,fun he => hn (h₂ he)⟩

theorem site : Prev (Edge.node s) i j ↔ Next s i j :=
  ⟨fun h => ⟨h.order,h.same,h.clear⟩,fun h => ⟨h.order,h.same,h.clear⟩⟩

theorem edge : Prev (Edge.arc s) i j ↔ Edge.Again s i j :=
  ⟨fun h => ⟨h.order,h.same,h.clear⟩,fun h => ⟨h.order,h.same,h.clear⟩⟩

theorem adjacent (hj : d<j) :
    Seen (Edge.node s) j d ↔ Seen (Edge.arc s) (j-1) d ∨ Seen (Edge.arc s) j d := by
  constructor
  · intro h
    obtain ⟨i,hp,hd⟩ := h.prev
    have hi := hp.order
    rcases Edge.exactly_one (site.mp hp) (by omega) with ⟨he,_⟩ | ⟨he,_⟩
    · exact .inl ⟨i-1,he.order,by omega,he.same⟩
    exact .inr ⟨i,hi,hd,he.same⟩
  rintro (⟨i,hi,hd,he⟩ | ⟨i,hi,hd,he⟩)
  · have ha := (Edge.ends.mp he).2
    rw [Nat.sub_add_cancel (by omega : 1≤j)] at ha
    exact ⟨i+1,by omega,by omega,ha⟩
  exact ⟨i,hi,hd,(Edge.ends.mp he).1⟩

end LangtonsAnt.SignTrace.Grid.Local.Recall

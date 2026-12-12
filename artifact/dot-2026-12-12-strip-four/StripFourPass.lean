import StripFourTrie

/-!
# Four-column strip: interpretation of the certificate

A pass is the complete view from one row. Moves staying strictly above
or below it are omitted; the pass may end inside or outside the row.
-/

namespace LangtonsAnt.StripFour
open Return

inductive Pass : Row → Place → List Bool → List Bool → Prop where
  | stop (r q) : Pass r q [] []
  | enterUp {r x l u} : Pass r (.here true x) l u → Pass r .below (x::l) u
  | enterDown {r x l u} : Pass r (.here false x) l u → Pass r .above l ((!x)::u)
  | exitUp {r : Row} {d x l u} :
      r.legal d x = true → r.out d x = true →
      Pass (r.next d x) .above l u → Pass r (.here d x) l ((!r.edge d x)::u)
  | exitDown {r : Row} {d x l u} :
      r.legal d x = true → r.out d x = false →
      Pass (r.next d x) .below l u → Pass r (.here d x) ((r.edge d x)::l) u

variable {r : Row} {q : Place} {l u : List Bool} {a b : Trie} {n : Nat}

theorem Trie.live_of_accept (h : a.accept l = true) : a.live = true := by
  cases l with
  | nil => exact h
  | cons x xs =>
    rw [Trie.accept,Bool.and_eq_true] at h
    exact h.1

theorem Pass.checked (hp : Pass r q l u) (hc : audit n a b r q = true)
    (hu : b.accept u = true) : a.accept l = true := by
  induction hp generalizing n a b with
  | stop r q =>
    have he := Trie.live_of_accept hu
    cases n with
    | zero => simp [audit,he] at hc
    | succ n =>
      simp only [audit,he,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hc
      exact hc.1
  | @enterUp r x l u h ih =>
    have he := Trie.live_of_accept hu
    cases n with
    | zero => simp [audit,he] at hc
    | succ n =>
      simp only [audit,he,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hc
      rw [Trie.accept,Bool.and_eq_true]
      refine ⟨hc.1,?_⟩
      cases x
      · exact ih hc.2.1 hu
      · exact ih hc.2.2 hu
  | @enterDown r x l u h ih =>
    rw [Trie.accept,Bool.and_eq_true] at hu
    cases n with
    | zero => simp [audit,hu.1] at hc
    | succ n =>
      simp only [audit,hu.1,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hc
      cases x
      · exact ih hc.2.1 hu.2
      · exact ih hc.2.2 hu.2
  | exitUp hlegal hout h ih =>
    rw [Trie.accept,Bool.and_eq_true] at hu
    cases n with
    | zero => simp [audit,hu.1] at hc
    | succ n =>
      simp only [audit,hu.1,hlegal,hout,Bool.not_true,Bool.false_or,Bool.and_eq_true,
        ↓reduceIte] at hc
      exact ih hc.2 hu.2
  | exitDown hlegal hout h ih =>
    have he := Trie.live_of_accept hu
    cases n with
    | zero => simp [audit,he] at hc
    | succ n =>
      simp only [audit,he,hlegal,hout,Bool.not_true,Bool.false_or,Bool.and_eq_true,
        Bool.false_eq_true,↓reduceIte] at hc
      rw [Trie.accept,Bool.and_eq_true]
      exact ⟨hc.1,ih hc.2 hu⟩

theorem Pass.sound (hp : Pass r .below l u) (hu : root.accept u = true) : root.accept l = true :=
  hp.checked (closed r.a r.b r.c r.d) hu

theorem joint_sound (hc : joint n a b = true) (hl : a.accept l = true)
    (hu : b.accept (l.map Bool.not) = true) : l.length<n := by
  induction n generalizing a b l with
  | zero => simp [joint,Trie.live_of_accept hl,Trie.live_of_accept hu] at hc
  | succ n ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      rw [Trie.accept,Bool.and_eq_true] at hl
      rw [List.map_cons,Trie.accept,Bool.and_eq_true] at hu
      simp only [joint,hl.1,hu.1,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hc
      rw [List.length_cons,Nat.succ_lt_succ_iff]
      cases x
      · exact ih hc.1 hl.2 hu.2
      · exact ih hc.2 hl.2 hu.2

theorem joint_limit {x : Bool} (hl : root.accept (x::l) = true)
    (hu : root.accept (l.map Bool.not) = true) : (x::l).length ≤ 21 := by
  rw [Trie.accept,Bool.and_eq_true] at hl
  exact joint_sound (compatible x) hl.2 hu

end LangtonsAnt.StripFour

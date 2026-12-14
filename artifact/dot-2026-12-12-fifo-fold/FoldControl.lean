import FoldReturn
import FoldPairs

/-!
# A finite first-in-first-out controller

Use origin zero for the left cut. The controller remembers the current
launch height and a queue of pairs of heights. It does not store the
physical time stamps, board outside the block, or durations of skipped
flights. The proofs supply those witnesses separately.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

abbrev Ticket := Int × Int

def row (s : State) (i : Nat) := (run s (i+1)).pos.2

inductive Tickets (s : State) : List Nat → List Ticket → Prop
  | nil : Tickets s [] []
  | cons {i r is q} (hf : Flight s 0 i r) (ht : Tickets s is q) :
      Tickets s (i::is) ((row s i,(run s r).pos.2)::q)

structure Cursor (s : State) (v : Point) (t a : Nat) (q : List Ticket) : Prop where
  start : Crossing 0 s a
  past : a<t
  here : ∀ j, a<j → j≤t → 0≤(run s j).pos.1
  records : ∃ is, Tickets s is q ∧ pending s 0 v.1 t=is++[a]

structure Gap (s : State) (R : Int) (t n : Nat) : Prop where
  time : t≤n
  away : ∀ j, t≤j → j<n → ¬(0≤(run s j).pos.1 ∧ (run s j).pos.1<R)

variable {s : State} {T P t n a b e i r : Nat} {v : Point} {R : Int}
  {q : List Ticket} {is : List Nat}

theorem Tickets.append (h : Tickets s is q) (hf : Flight s 0 a r) :
    Tickets s (is++[a]) (q++[(row s a,(run s r).pos.2)]) := by
  induction h with
  | nil => exact .cons hf .nil
  | cons h _ ih => exact .cons h ih

theorem Gap.tape_fixed (h : Gap s R t n) : tape s 0 R n=tape s 0 R t := by
  have ht := h.time
  have he : List.range n = List.range t ++ (List.range (n-t)).map (t+·) := by
    rw [←List.range_add,show t+(n-t)=n by omega]
  have hh : (((List.range (n-t)).map (t+·)).filter (inBlock s 0 R))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj he'
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    have := List.mem_range.mp hk
    exact h.away _ (by omega) (by omega) (of_decide_eq_true he')
  rw [tape,he,List.filter_append,hh,List.append_nil]
  rfl

theorem Gap.board (h : Gap s R t n) {p : Point} (hx : 0≤p.1 ∧ p.1<R) :
    (run s n).board p=(run s t).board p := by
  induction n with
  | zero => rw [show t=0 by have := h.time;omega]
  | succ n ih =>
    have ht := h.time
    by_cases he : n+1=t
    · rw [he]
    have hn : p≠(run s n).pos := fun hp => h.away n (by omega) (by omega) (hp ▸ hx)
    change LangtonsAnt.flip (run s n).board (run s n).pos p=_
    rw [flip_other _ hn]
    exact ih ⟨by omega,fun j hj hj' => h.away j hj (by omega)⟩

theorem Cursor.next (h : Cursor s v t a q)
    (hx : 0≤(run s (t+1)).pos.1) (hr : (run s (t+1)).pos.1<v.1) :
    Cursor s v (t+1) a q ∧ eastEntries 0 s (t+1)=eastEntries 0 s t := by
  have hcur := h.here t h.past (Nat.le_refl _)
  have he := entries_skip (show ¬Crossing 0 s t from fun he => he.1 hcur)
  have he' := entries_skip (show ¬Crossing v.1 s t from fun he => Int.not_le_of_gt hr he.2)
  refine ⟨⟨h.start,by have := h.past;omega,?_,?_⟩,he⟩
  · intro j hj hj'
    by_cases eq : j=t+1
    · exact eq.symm ▸ hx
    exact h.here j hj (by omega)
  · obtain ⟨l,hl,hq⟩ := h.records
    exact ⟨l,hl,by rw [pending,he,he'];exact hq⟩

theorem Panel.load (h : Panel s T P v 0) (hl : LastEastCrossing s 0 e)
    (c : Cursor s v t a q) (hw : (run s (t+1)).pos.1<0) :
    ∃ b, t+1≤b ∧ b≤e ∧ Gap s v.1 (t+1) (b+1) ∧
      Cursor s v (b+1) b (q++[(row s a,(run s (t+1)).pos.2)]) ∧
      eastEntries 0 s (b+1)=eastEntries 0 s t ++ [b] := by
  have ha := c.past
  have hc : Flight s 0 a (t+1) :=
    ⟨c.start,by omega,fun j hj hj' => c.here j hj (by omega),hw⟩
  have hlt : t+1≤e := Nat.le_of_not_lt (fun he => Int.not_le_of_gt hw (hl.2 _ he))
  obtain ⟨j,hj,⟨hj',hx⟩,hmin⟩ := least_witness
    (fun j => t+1≤j ∧ 0≤(run s j).pos.1) (e+1) ⟨by omega,hl.1.2⟩
  have hne : j≠t+1 := by intro he;rw [he] at hx;omega
  obtain ⟨b,rfl⟩ : ∃ b, j=b+1 := ⟨j-1,by omega⟩
  have hg (i : Nat) (hi : t+1≤i) (hi' : i<b+1) : (run s i).pos.1<0 :=
    Int.lt_of_not_ge (fun h₁ => hmin i hi' ⟨hi,h₁⟩)
  have hb : Crossing 0 s b := ⟨Int.not_le_of_gt (hg _ (by omega) (by omega)),hx⟩
  have he (R : Int) (hr : 0≤R) : eastEntries R s b=eastEntries R s t :=
    entries_flat (by omega) fun i hi hi' hu =>
      Int.not_le_of_gt (Int.lt_of_lt_of_le (hg (i+1) (by omega) (by omega)) hr) hu.2
  refine ⟨b,by omega,by omega,⟨by omega,fun i h₁ h₂ h₃ =>
      Int.not_le_of_gt (hg i h₁ h₂) h₃.1⟩,
    ⟨hb,by omega,?_,?_⟩,by rw [entries_enter hb,he 0 (Int.le_refl _)]⟩
  · intro i hi hi'
    rwa [show i=b+1 by omega]
  · obtain ⟨l,hl,hq⟩ := c.records
    refine ⟨l++[a],hl.append hc,?_⟩
    have hp := h.push hb
    rw [Int.zero_add] at hp
    rw [hp,←hq]
    unfold pending
    rw [he 0 (Int.le_refl _),he v.1 (Int.le_of_lt h.advance)]

#print axioms Gap.board
#print axioms Cursor.next
#print axioms Panel.load

end LangtonsAnt.FreshPieces.Fold

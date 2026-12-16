import QuietXorPrice

/-!
# The eight-incidence discount can only occur on mixed two-site stripes

A mixed stripe is counted once, even if contributions of other
stripes overlap its time window. Homogeneity of the reference
coloring on the entire stripe is sufficient but not necessary
to avoid this discount.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.XorArea
open Loans (Cross)
open BoardTrace (coord)
open HueArea (count)
open Tubes (area)

variable {s : State} {b : Bool} {X : Int} {n a z : Nat} {p q : Point} {xs : List Point}

theorem nonempty (hp : p∈xs) (hq : q∈xs) (he : s.board p≠s.board q) (c : Bool) :
    0<(select c xs s).length := by
  by_cases ht : s.board p=c
  · exact List.length_pos_iff.mpr (List.ne_nil_of_mem (a:=p)
      (List.mem_filter.mpr ⟨hp,decide_eq_true ht⟩))
  have hu : s.board q=c := by
    cases ha : s.board p <;> cases hb : s.board q <;> cases c <;> simp_all
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem (a:=q)
    (List.mem_filter.mpr ⟨hq,decide_eq_true hu⟩))

theorem only_mixed (h : Cross s b X n)
    (hn : ∀ p∈bucket s b X n, ∀ q∈bucket s b X n, p≠q → checkerSign p≠checkerSign q) :
    mixed s b X n=1 := by
  obtain ⟨p,hp,q,hq,hne,he⟩ := pair h
  have hu := hn p hp q hq hne
  have hd : s.board p≠s.board q := fun hh => hu (he hh)
  have hs : [p,q]⊆bucket s b X n := by simp [hp,hq]
  have hr : bucket s b X n⊆[p,q] := by
    intro r hm
    by_cases h₁ : r=p
    · simp [h₁]
    by_cases h₂ : r=q
    · simp [h₂]
    have := hn r hm p hp h₁
    have := hn r hm q hq h₂
    have := checkerSign_eq_one_or_neg_one r
    have := checkerSign_eq_one_or_neg_one p
    have := checkerSign_eq_one_or_neg_one q
    omega
  have ht : (bucket s b X n).Nodup := (nodup s n).filter _
  have hv : [p,q].Nodup := by simp [hne]
  have hl : (bucket s b X n).length=2 :=
    Nat.le_antisymm (ht.length_le_of_subset hr) (hv.length_le_of_subset hs)
  exact ite_eq_left ⟨hl,nonempty hp hq hd true,nonempty hp hq hd false⟩

theorem charge (h : Cross s b X n)
    (ha : a≤n-(2*Loans.depth s b X n+4)) (hz : n+2*Loans.depth s b X n+6≤z) :
    8*Loans.depth s b X n+8 ≤
      area (count s (bucket s b X n)) a z+8*mixed s b X n := by
  have hc := baseline h (a:=a) (z:=z) (by omega) (by omega)
  by_cases hm : mixed s b X n=1
  · omega
  apply Classical.byContradiction
  intro ht
  apply hm
  apply only_mixed h
  intro p hp q hq hn he
  have := homogeneous h hp hq hn he ha hz
  omega

theorem mixed_le (s : State) (b : Bool) (X : Int) (n : Nat) (c : Bool) :
    mixed s b X n≤(select c (bucket s b X n) s).length := by
  unfold mixed
  dsimp only
  split
  · cases c <;> omega
  exact Nat.zero_le _

theorem flat (h : ∀ p∈bucket s b X n, ∀ q∈bucket s b X n, s.board p=s.board q) :
    mixed s b X n=0 := by
  unfold mixed
  dsimp only
  split
  · rename_i he
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp he.2.1)
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp he.2.2)
    have ha : s.board p=true := of_decide_eq_true (List.mem_filter.mp hp).2
    have hb : s.board q=false := of_decide_eq_true (List.mem_filter.mp hq).2
    rw [h _ (List.mem_filter.mp hp).1 _ (List.mem_filter.mp hq).1,hb] at ha
    contradiction
  rfl

end LangtonsAnt.BlackCountBound.Sluice.XorArea

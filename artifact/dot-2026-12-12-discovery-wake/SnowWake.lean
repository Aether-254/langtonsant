import SnowHail

/-!
# Charging only black first discoveries inside a window

The origin used for freshness and colors stays fixed at time
zero. Neither the black-horizon budget nor a second run started
at the left endpoint is needed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake
open Ink Survey Hail Late

def marks (s : State) (T n : Nat) : Nat :=
  ((List.range n).filter (fun i =>
    Survey.fresh s (T+i) && s.board (run s (T+i)).pos)).length

theorem balance (s : State) (T n : Nat) :
    reach s (T+n)+white s T=white s (T+n)+reach s T+marks s T n := by
  induction n with
  | zero => rw [Nat.add_zero,Nat.add_comm] <;> rfl
  | succ n ih =>
    have he : marks s T (n+1)=marks s T n+
        (if Survey.fresh s (T+n) && s.board (run s (T+n)).pos then 1 else 0) := by
      unfold marks
      rw [List.range_succ,List.filter_append,List.length_append]
      cases h : Survey.fresh s (T+n) && s.board (run s (T+n)).pos <;> simp [List.filter,h]
    unfold reach at ih ⊢
    rw [he,←Nat.add_assoc,white_step,tick,advance,Bool.and_true]
    cases hf : Survey.fresh s (T+n) with
    | true =>
      rw [(fresh_iff.mp hf).ink]
      cases s.board (run s (T+n)).pos <;> simp only
        [Bool.not_false,Bool.not_true,Bool.true_and,ite_true,Bool.false_eq_true,ite_false] <;> omega
    | false =>
      simp only [Bool.false_and,Bool.false_eq_true,ite_false,Nat.add_zero]
      exact ih

theorem mark_bound {s : State} {ps : List Point} (hc : ∀ p, s.board p=true → p∈ps)
    (T n : Nat) : marks s T n≤ps.length := by
  have := balance s T n
  have := charge hc (T+n)
  have := early s T
  omega

theorem mark_free {s : State} {T n : Nat}
    (h : ∀ i, T≤i → i<T+n → Safe s i) : marks s T n=0 := by
  unfold marks
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro i hi
  change (Survey.fresh s (T+i) && s.board (run s (T+i)).pos)≠true
  have hi' := List.mem_range.mp hi
  cases hf : Survey.fresh s (T+i) with
  | false => simp
  | true =>
    have hx := fresh_iff.mp hf
    rw [←hx.ink,(h _ (by omega) (by omega)).white hx]
    simp

#print axioms balance
#print axioms mark_bound
#print axioms mark_free
end LangtonsAnt.Oblique.Clock.Snow.Wake

/-!
# Reuse the ordinary rows and keep unspent reserve at the end

Every ordinary row leads to an ordinary row. The potential
hold(s,T) can thus contribute only when the unique exceptional
return occurs inside the requested half-open window.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake
open Ink Survey Hail Late

variable {s : State} {T n k i : Nat} {x : Card} {rows : List Card}

private theorem follow (h : Tail s i x.past) (hm : Mark s i x.tag)
    (hl : x.prime=false) (hg : checkRow rows x=true) :
    ∃ y∈rows, Tail s (i+1) y.past ∧ Mark s (i+1) y.tag ∧ y.prime=false ∧
      6*white s (i+1)+reach s i+y.credit+hold s (i+1) ≤
      6*white s i+reach s (i+1)+3+x.credit+hold s i := by
  obtain ⟨z,hu,hz,hh⟩ := classify hm (eligible h hm hg)
  simp only [edgeOK] at hu
  split at hu
  · contradiction
  next y hy =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at hu
    have h₀ : y.prime=false := Bool.eq_false_iff.mpr (fun e =>
      Bool.false_ne_true (hl.symm.trans (hu.2.2.1 e).1))
    refine ⟨y,List.mem_of_getElem? hy,h.extend.keep hu.1,?_,h₀,?_⟩
    · rw [hu.2.1]
      exact hh
    · have hp := payment h (by simp [hl]) hz y
      have hw := hu.2.2.2
      unfold reach
      rw [white_step,tick,advance,Bool.and_true]
      simp only [extra,hl,h₀,Bool.false_eq_true,ite_false] at hp
      omega

theorem follow_chain (hc : cert rows=true) (hx : x∈rows) (h : Tail s T x.past)
    (hm : Mark s T x.tag) (hl : x.prime=false) (n : Nat) :
    5*gain s T n+hold s (T+n) ≤
      3*n+6*marks s T n+x.credit+hold s T := by
  simp only [cert,Bool.and_eq_true,List.all_eq_true] at hc
  have aux (k : Nat) : ∃ y∈rows, Tail s (T+k) y.past ∧ Mark s (T+k) y.tag ∧
      y.prime=false ∧
      6*white s (T+k)+reach s T+y.credit+hold s (T+k) ≤
      6*white s T+reach s (T+k)+3*k+x.credit+hold s T := by
    induction k with
    | zero =>
      rw [Nat.add_zero]
      exact ⟨x,hx,h,hm,hl,by omega⟩
    | succ k ih =>
      obtain ⟨v,hv,he,hm',hl',hp⟩ := ih
      obtain ⟨y,hy,ha,hh,hb,hw⟩ := follow he hm' hl' (hc.2 v hv)
      rw [←Nat.add_assoc]
      exact ⟨y,hy,ha,hh,hb,by omega⟩
  obtain ⟨_,_,_,_,_,hw⟩ := aux n
  have := balance s T n
  have := gap s T n
  unfold gain
  omega

def Seed (xs : List Bool) (k : Nat) : Prop :=
  ∃ x∈cards, x.past=xs ∧ x.tag=0 ∧ x.prime=false ∧ x.credit=k

theorem seed_at {xs : List Bool} {k : Nat}
    (a : Fin cards.length)
    (h : cards[a.val].past=xs ∧ cards[a.val].tag=0 ∧
      cards[a.val].prime=false ∧ cards[a.val].credit=k) : Seed xs k :=
  ⟨cards[a.val],List.getElem_mem a.isLt,h⟩

theorem start_at {xs : List Bool} (hs : Seed xs k) (h : Tail s T xs) (n : Nat) :
    5*gain s T n+hold s (T+n) ≤ 3*n+6*marks s T n+k+hold s T := by
  obtain ⟨x,hx,rfl,ht,hp,rfl⟩ := hs
  exact follow_chain verified hx h (by rw [ht];exact Mark.clear _) hp n

theorem stationary (h : ∀ i, T≤i → i<T+n → ¬ExceptionAt s i) :
    hold s T≤hold s (T+n) := by
  by_cases hf : Future s T
  · obtain ⟨i,hi,he⟩ := hf
    have := Nat.le_of_not_gt (fun hc => h i hi hc he)
    rw [reserve (show Future s (T+n) from ⟨i,this,he⟩)]
    exact budget s T
  rw [spent hf]
  exact Nat.zero_le _

#print axioms follow_chain
#print axioms seed_at
#print axioms start_at
#print axioms stationary
end LangtonsAnt.Oblique.Clock.Snow.Wake

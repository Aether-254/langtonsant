import FoldFilm

/-!
# First excursion recorded by a film

A genuine step from the active half-plane cannot land at the entry
port facing east. Hence the film either ends immediately or has a
first full return to the west, followed by the remaining record.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s t : State} {Y : Int} {l a : List Int}

private theorem first_visits (s : State) (X : Int) (n : Nat) :
    visits s X (1+n)=stamp s X ++ visits (step s) X n := by
  rw [visits_add,visits,visits,List.nil_append]
  rfl

private theorem fresh_off (hs : 1≤s.pos.1) (ht : Entry (step s)) : False := by
  have hm : (step s).pos=move s.pos (step s).dir := rfl
  rw [ht.2,move] at hm
  have hx := congrArg Prod.fst hm
  have := ht.1
  simp only at hx
  omega

theorem Film.span (h : Film Y s t l a) (hs : 1≤s.pos.1) (ht : Entry t) :
    (s=t ∧ l=[] ∧ a=[]) ∨
    ∃ n r b, 0<n ∧ (run s n).pos.1<1 ∧ (∀ j, j<n → 1≤(run s j).pos.1) ∧
      l=visits s 1 n ++ r ∧ a=visits s (Y+1) n ++ b ∧ Film Y (run s n) t r b := by
  induction h with
  | stop => exact .inl ⟨rfl,rfl,rfl⟩
  | off hw _ _ _ _ => omega
  | @tick s t l a hx h ih =>
    by_cases hw : (step s).pos.1<1
    · refine .inr ⟨1,l,a,by decide,hw,?_,rfl,rfl,h⟩
      intro j hj
      rwa [show j=0 by omega,run_zero]
    rcases ih (Int.le_of_not_gt hw) ht with ⟨he,_,_⟩|⟨n,r,b,_,hf,hp,hl,ha,hg⟩
    · exact (fresh_off hx (he.symm ▸ ht)).elim
    refine .inr ⟨1+n,r,b,by omega,?_,?_,?_,?_,?_⟩
    · rw [run_add];exact hf
    · rintro (_|j) hj
      · exact hx
      rw [Nat.add_comm,run_add]
      exact hp j (by omega)
    · rw [hl,first_visits,List.append_assoc]
    · rw [ha,first_visits,List.append_assoc]
    rw [run_add];exact hg

#print axioms Film.span

end LangtonsAnt.FreshPieces.Fold

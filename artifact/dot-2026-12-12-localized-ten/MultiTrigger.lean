import MultiGuard

/-!
# Local wall obligations at a first reach

Outside cells in remote channels cannot pay for this crossing. For each
ten-row aperture containing the observed exit row, some query must lie
on one of the two flanking rows or see a site initially black in the
launch rectangle. No bound on the number of entries is used.
-/

namespace LangtonsAnt.AxialTen.Local
open Generated (roster certified)

variable {X B : Int} {s : State} {n : Nat}

theorem unaligned (hw : s.pos.1<X)
    (hz : ∀ p : Point, X≤p.1 → p.1<X+21 → B≤p.2 → p.2<B+10 → s.board p=false)
    (hg : ∀ i, i<n → RimFree X B (run s i))
    (hy : Inside B (run s n).pos) :
    (run s n).pos.1<X+21 := by
  have hpar : 0≤axisParity s ∧ axisParity s<2 := by unfold axisParity;omega
  have hs : ∃ A : Int, X≤A ∧ A≤X+1 ∧ (A+B+1)%2=axisParity s := by
    by_cases hp : (X+B+1)%2=axisParity s
    · exact ⟨X,by omega⟩
    · exact ⟨X+1,by omega⟩
  obtain ⟨A,hl,hu,hp⟩ := hs
  have hh := local_barrier (T:=roster) (X:=A) (B:=B) (s:=s) (n:=n) certified
  rw [show roster.width=20 by rfl] at hh
  have := hh (by omega)
    (fun p hx hxt hy₀ hy₁ => hz p (by omega) (by omega) hy₀ hy₁) hp
    (fun i hi hx => hg i hi (by omega)) hy
  omega

theorem trigger (hw : s.pos.1<X) (he : X+21≤(run s n).pos.1)
    (hy : Inside B (run s n).pos) :
    ∃ i, i<n ∧ X≤(run s i).pos.1 ∧
      ((run s i).pos.2=B-1 ∨ (run s i).pos.2=B+10 ∨
        ((run s i).pos.1<X+21 ∧ Inside B (run s i).pos ∧ s.board (run s i).pos=true)) := by
  apply Classical.byContradiction
  intro hn
  let t : State := {s with board := fun p =>
    if X≤p.1 ∧ p.1<X+21 ∧ B≤p.2 ∧ p.2<B+10 then false else s.board p}
  have hh : ∀ i, i≤n → (run s i).pos=(run t i).pos := by
    apply StripFour.replay_on_queries (s:=s) (t:=t) rfl rfl
    intro i hi
    change _ = if X≤(run s i).pos.1 ∧ (run s i).pos.1<X+21 ∧
        B≤(run s i).pos.2 ∧ (run s i).pos.2<B+10 then false else _
    split
    · rename_i hx
      cases hb : s.board (run s i).pos with
      | false => rfl
      | true => exact False.elim (hn ⟨i,hi,hx.1,Or.inr (Or.inr ⟨hx.2.1,hx.2.2,hb⟩)⟩)
    · rfl
  rw [hh n (by omega)] at he hy
  apply Int.not_lt_of_ge he
  apply unaligned (s:=t) (B:=B) hw _ _ hy
  · intro p hx ht hl hu
    exact ite_eq_left ⟨hx,ht,hl,hu⟩
  · intro i hi
    unfold RimFree
    rw [←hh i (by omega)]
    intro hx
    exact ⟨fun h => hn ⟨i,hi,hx,Or.inl h⟩,fun h => hn ⟨i,hi,hx,Or.inr (Or.inl h)⟩⟩

private theorem first_hit (hw : s.pos.1<X) (he : X+21≤(run s n).pos.1) :
    ∃ t, t<n ∧ (run s t).pos.1=X+20 ∧ (run s (t+1)).pos.1=X+21 ∧
      (run s (t+1)).pos.2=(run s t).pos.2 ∧ ∀ i, i≤t → (run s i).pos.1<X+21 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ t, t<n ∧ X+21≤(run s t).pos.1
    · obtain ⟨t,ht,hx⟩ := h
      obtain ⟨j,hj,hh⟩ := ih t ht hx
      exact ⟨j,by omega,hh⟩
    cases n with
    | zero => rw [run_zero] at he;omega
    | succ n =>
      have hh : ∀ i, i≤n → (run s i).pos.1<X+21 :=
        fun i hi => Int.lt_of_not_ge (fun hx => h ⟨i,by omega,hx⟩)
      refine ⟨n,by omega,?_,?_,?_,hh⟩
      all_goals
        have := hh n (by omega)
        rw [run_succ] at he
        simp only [run_succ,step] at he ⊢
        cases hd : turn ((run s n).board (run s n).pos) (run s n).dir <;>
          rw [hd] at he <;> simp [move] at he ⊢ <;> omega

theorem face (hw : s.pos.1<X) (he : X+21≤(run s n).pos.1) :
    ∃ t, t<n ∧ (run s t).pos.1=X+20 ∧ (run s (t+1)).pos.1=X+21 ∧
      (run s (t+1)).pos.2=(run s t).pos.2 ∧
      ∀ B, Inside B (run s t).pos →
        ∃ i, i≤t ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+21 ∧
          ((run s i).pos.2=B-1 ∨ (run s i).pos.2=B+10 ∨
           (Inside B (run s i).pos ∧ s.board (run s i).pos=true)) := by
  obtain ⟨t,ht,hx,hx',hy,hpre⟩ := first_hit hw he
  refine ⟨t,ht,hx,hx',hy,?_⟩
  intro B hB
  have hB' : Inside B (run s (t+1)).pos := by unfold Inside;rw [hy];exact hB
  obtain ⟨i,hi,hl,hg⟩ := trigger hw (Int.le_of_eq hx'.symm) hB'
  refine ⟨i,by omega,hl,hpre i (by omega),?_⟩
  rcases hg with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h.2)

end LangtonsAnt.AxialTen.Local

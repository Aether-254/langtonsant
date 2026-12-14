import TenFly

/-!
# A parity-aligned white barrier with an open west mouth

Every query inside the longitudinal slab must stay in the chosen ten
rows; outside it we impose no restriction. The final position itself
need not be one of the queries. The unaligned result costs a single
additional column.
-/

namespace LangtonsAnt.AxialTen

variable {T : Table} {X B : Int} {s : State} {n : Nat}

theorem phase_prefix (h : T.Checked) (hv : Phase T X B s)
    (hp : (X+B+1)%2=axisParity s)
    (hb : ∀ i, i<n → T.Band X B (run s i)) :
    (run s n).pos.1 < X+T.width := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => rw [run_zero];exact hv.bound h
    | succ n =>
      have hb₀ := hb 0 (by omega)
      rw [run_zero] at hb₀
      obtain ⟨hx,hnext⟩ := hv.progress h hp hb₀
      have hstep (k : Nat) : run s (k+1)=run (step s) k := by
        rw [Nat.add_comm,run_add,show run s 1=step s by rw [run_succ,run_zero]]
      rw [hstep]
      have hb' : ∀ i, i<n → T.Band X B (run (step s) i) := by
        intro i hi
        rw [←hstep]
        exact hb _ (by omega)
      have hp' := hp.trans (axisParity_step s).symm
      rcases hnext with h₁|h₂
      · exact ih _ (by omega) h₁ hp' hb'
      · cases n with
        | zero => rw [run_zero];exact hx
        | succ n =>
          have hb₁ := hb' 0 (by omega)
          rw [run_zero] at hb₁
          have hstep' (k : Nat) : run (step s) (k+1)=run (step (step s)) k := by
            rw [Nat.add_comm,run_add,show run (step s) 1=step (step s) by rw [run_succ,run_zero]]
          rw [hstep']
          apply ih n (by omega) (h₂ hb₁) (hp'.trans (axisParity_step _).symm)
          intro i hi
          rw [←hstep']
          exact hb' _ (by omega)

theorem prefix_barrier (h : T.Checked) (hw : s.pos.1<X)
    (hz : ∀ p : Point, X≤p.1 → p.1<X+T.width → B≤p.2 → p.2<B+10 →
      s.board p=false)
    (hp : (X+B+1)%2=axisParity s)
    (hb : ∀ i, i<n → X≤(run s i).pos.1 → (run s i).pos.1<X+T.width →
      B≤(run s i).pos.2 ∧ (run s i).pos.2<B+10) :
    (run s n).pos.1 < X+T.width :=
  phase_prefix h (begin_phase h hw hz) hp hb

theorem fresh_barrier (h : T.Checked) (hw : s.pos.1<X)
    (hz : ∀ p : Point, X≤p.1 → p.1<X+T.width+1 → B≤p.2 → p.2<B+10 →
      s.board p=false)
    (he : X+T.width+1≤(run s n).pos.1) :
    ∃ i, i<n ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+T.width+1 ∧
      ((run s i).pos.2<B ∨ B+10≤(run s i).pos.2) := by
  let A := if (X+B+1)%2=axisParity s then X else X+1
  obtain ⟨ha,ha',hp⟩ : X≤A ∧ A≤X+1 ∧ (A+B+1)%2=axisParity s := by
    have ht : 0≤axisParity s ∧ axisParity s<2 := by unfold axisParity;omega
    unfold A
    split <;> omega
  apply Classical.byContradiction
  intro hn
  suffices (run s n).pos.1<A+T.width by omega
  apply prefix_barrier h (by omega) _ hp
  · intro i hi hl hr
    have : ¬ ((run s i).pos.2<B ∨ B+10≤(run s i).pos.2) :=
      fun hbad => hn ⟨i,hi,by omega,by omega,hbad⟩
    omega
  · intro p hl hr hu hv
    exact hz p (by omega) (by omega) hu hv

#print axioms prefix_barrier
#print axioms fresh_barrier

end LangtonsAnt.AxialTen

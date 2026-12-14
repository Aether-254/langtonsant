import MultiPark

/-!
# A barrier that ignores distant lateral motion
-/

namespace LangtonsAnt.AxialTen.Local

variable {T : Table} {X B : Int} {s : State} {n : Nat}

theorem ready_bound (h : T.Checked) (hr : Ready T X B s)
    (hy : Inside B s.pos) : s.pos.1<X+T.width := by
  rcases hr with ⟨ha,_⟩|⟨_,_,hv⟩
  · exact Int.lt_of_lt_of_le (Or.resolve_right ha (by intro hn;exact hn hy)) (by omega)
  · exact hv.bound h

/-- A one- or two-query progress rule. In the two-query case, the
intermediate site still obeys the local east bound. -/
theorem progress (h : T.Checked) (hr : Ready T X B s)
    (hp : (X+B+1)%2=axisParity s)
    (h₀ : RimFree X B s) (h₁ : RimFree X B (step s)) :
    (Inside B (step s).pos → (step s).pos.1<X+T.width) ∧
      (Ready T X B (step s) ∨
        (RimFree X B (step (step s)) → Ready T X B (step (step s)))) := by
  rcases hr with ⟨ha,hd⟩|⟨hx,hy,hv⟩
  · have hh := parked_step hd ha h₀
    exact ⟨ready_bound h hh,Or.inl hh⟩
  obtain ⟨hb,hnext⟩ := hv.progress h hp (fun _ _ => hy)
  have hy' := stays_from_active hx hy h₁
  refine ⟨fun _ => hb,?_⟩
  rcases hnext with hh|hh
  · exact Or.inl (ready_of_phase hh (fun _ => hy'))
  · exact Or.inr (fun h₂ => ready_of_phase (hh (fun _ _ => hy')) (stays hy' h₂))

theorem guarded (h : T.Checked) (hr : Ready T X B s)
    (hp : (X+B+1)%2=axisParity s)
    (hg : ∀ i, i≤n → RimFree X B (run s i))
    (hy : Inside B (run s n).pos) : (run s n).pos.1<X+T.width := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => rw [run_zero] at hy ⊢;exact ready_bound h hr hy
    | succ n =>
      have hstep (k : Nat) : run s (k+1)=run (step s) k := by
        rw [Nat.add_comm,run_add,show run s 1=step s by rw [run_succ,run_zero]]
      have hg' : ∀ i, i≤n → RimFree X B (run (step s) i) := by
        intro i hi
        rw [←hstep]
        exact hg _ (by omega)
      have h₀ := hg 0 (by omega)
      have h₁ := hg' 0 (by omega)
      rw [run_zero] at h₀ h₁
      obtain ⟨hx,hnext⟩ := progress h hr hp h₀ h₁
      rw [hstep] at hy ⊢
      have hp' := hp.trans (axisParity_step s).symm
      rcases hnext with h₁|h₂
      · exact ih _ (by omega) h₁ hp' hg' hy
      · cases n with
        | zero => rw [run_zero] at hy ⊢;exact hx hy
        | succ n =>
          have hstep' (k : Nat) : run (step s) (k+1)=run (step (step s)) k := by
            rw [Nat.add_comm,run_add,show run (step s) 1=step (step s) by rw [run_succ,run_zero]]
          have hh := hg' 1 (by omega)
          rw [hstep' 0,run_zero] at hh
          rw [hstep'] at hy ⊢
          apply ih n (by omega) (h₂ hh) (hp'.trans (axisParity_step _).symm) _ hy
          intro i hi
          rw [←hstep']
          exact hg' _ (by omega)

/-- White launch rectangle. Once the two neighboring rows are avoided
east of the mouth, no time bound or lateral bound elsewhere is needed. -/
theorem local_barrier (h : T.Checked) (hw : s.pos.1<X)
    (hz : ∀ p : Point, X≤p.1 → p.1<X+T.width → B≤p.2 → p.2<B+10 →
      s.board p=false)
    (hp : (X+B+1)%2=axisParity s)
    (hg : ∀ i, i<n → RimFree X B (run s i))
    (hy : Inside B (run s n).pos) : (run s n).pos.1<X+T.width := by
  apply guarded h (ready_of_phase (begin_phase h hw hz) (by intro hx;omega)) hp _ hy
  intro i hi
  by_cases he : i<n
  · exact hg i he
  subst_vars
  rw [show i=n by omega]
  intro _
  unfold Inside at hy
  omega

end LangtonsAnt.AxialTen.Local

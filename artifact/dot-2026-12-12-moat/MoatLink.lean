import MultiGuard

/-!
# Parking on both sides of an unopened face

The local table is used west to east. We permit completely unrelated
motion even *east* of the target face Z, so long as the target face
is not entered from that side.
-/

namespace LangtonsAnt.AxialTen.Local

variable {T : Table} {X B Z : Int} {s : State} {n : Nat}

def Walls (X B Z : Int) (s : State) : Prop := s.pos.1≤Z → RimFree X B s

def Gate (B Z : Int) (s : State) : Prop :=
  Z<s.pos.1 → (step s).pos.1=Z → ¬ Inside B (step s).pos

def Linked (T : Table) (X B Z : Int) (s : State) : Prop :=
  Ready T X B s ∨ (Z<s.pos.1 ∧ Park T X B s.board)

theorem link_bound (h : T.Checked) (hr : Linked T X B Z s)
    (hy : Inside B s.pos) (he : s.pos.1≤Z) : s.pos.1<X+T.width := by
  rcases hr with hr|⟨hx,_⟩
  · exact ready_bound h hr hy
  · omega

private theorem far_flip (h : T.Checked) (hd : X+T.width≤Z)
    (hp : Park T X B s.board) (hx : Z<s.pos.1) : Park T X B (step s).board := by
  obtain ⟨i,c,hi,hc,hcol,hright,hw⟩ := hp
  have := h.seam_lt hi
  refine ⟨i,c,hi,hc,hcol.away (p:=s.pos) (by omega),?_,hw⟩
  intro x y hx' ht hy
  change flip _ _ _ = _
  rw [flip_other _ (by intro he;rw [←he] at hx;dsimp only at hx;omega),hright x y hx' ht hy]

private theorem far_step (h : T.Checked) (hd : X+T.width≤Z)
    (hp : Park T X B s.board) (hx : Z<s.pos.1) (hg : Gate B Z s) :
    Linked T X B Z (step s) := by
  have hr := far_flip h hd hp hx
  by_cases he : Z<(step s).pos.1
  · exact Or.inr ⟨he,hr⟩
  have he' : (step s).pos.1=Z := by
    simp only [step,AxialNine.move_x] at he ⊢
    cases hw : turn (s.board s.pos) s.dir <;> rw [hw] at he <;>
      simp [AxialNine.dx] at he ⊢ <;> omega
  exact Or.inl (Or.inl ⟨Or.inr (hg hx he'),hr⟩)

theorem link_progress (h : T.Checked) (hd : X+T.width≤Z) (hr : Linked T X B Z s)
    (hp : (X+B+1)%2=axisParity s) (hg : Gate B Z s)
    (h₀ : Walls X B Z s) (h₁ : Walls X B Z (step s)) :
    (Inside B (step s).pos → (step s).pos.1≤Z → (step s).pos.1<X+T.width) ∧
      (Linked T X B Z (step s) ∨
        (Walls X B Z (step (step s)) → Linked T X B Z (step (step s)))) := by
  have easy : Linked T X B Z (step s) →
      (Inside B (step s).pos → (step s).pos.1≤Z → (step s).pos.1<X+T.width) ∧
      (Linked T X B Z (step s) ∨
        (Walls X B Z (step (step s)) → Linked T X B Z (step (step s)))) :=
    fun h' => ⟨link_bound h h',Or.inl h'⟩
  rcases hr with (⟨ha,hdock⟩|⟨hx,hy,hv⟩)|⟨hx,hpark⟩
  · by_cases he : Z<s.pos.1
    · exact easy (far_step h hd hdock he hg)
    · exact easy (Or.inl (parked_step hdock ha (h₀ (by omega))))
  · obtain ⟨hb,hnext⟩ := hv.progress h hp (fun _ _ => hy)
    have hy' := stays_from_active hx hy (h₁ (by omega))
    rcases hnext with hnext|hnext
    · exact easy (Or.inl (ready_of_phase hnext (fun _ => hy')))
    refine ⟨fun _ _ => hb,Or.inr ?_⟩
    intro h₂
    have hv' := hnext (fun _ _ => hy')
    have := hv'.bound h
    exact Or.inl (ready_of_phase hv' (stays hy' (h₂ (by omega))))
  · exact easy (far_step h hd hpark hx hg)

theorem linked_barrier (h : T.Checked) (hd : X+T.width≤Z) (hr : Linked T X B Z s)
    (hp : (X+B+1)%2=axisParity s)
    (hw : ∀ i, i≤n → Walls X B Z (run s i))
    (hg : ∀ i, i<n → Gate B Z (run s i))
    (hy : Inside B (run s n).pos) (he : (run s n).pos.1≤Z) :
    (run s n).pos.1<X+T.width := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => rw [run_zero] at hy he ⊢;exact link_bound h hr hy he
    | succ n =>
      have hstep (k : Nat) : run s (k+1)=run (step s) k := by
        rw [Nat.add_comm,run_add,show run s 1=step s by rw [run_succ,run_zero]]
      have hw' : ∀ i, i≤n → Walls X B Z (run (step s) i) := by
        intro i hi
        rw [←hstep]
        exact hw _ (by omega)
      have hg' : ∀ i, i<n → Gate B Z (run (step s) i) := by
        intro i hi
        rw [←hstep]
        exact hg _ (by omega)
      have h₀ := hw 0 (by omega)
      have h₁ := hw' 0 (by omega)
      have hg₀ := hg 0 (by omega)
      rw [run_zero] at h₀ h₁ hg₀
      obtain ⟨hx,hnext⟩ := link_progress h hd hr hp hg₀ h₀ h₁
      rw [hstep] at hy he ⊢
      have hp' := hp.trans (axisParity_step s).symm
      rcases hnext with h₁|h₂
      · exact ih _ (by omega) h₁ hp' hw' hg' hy he
      · cases n with
        | zero => rw [run_zero] at hy he ⊢;exact hx hy he
        | succ n =>
          have hstep' (k : Nat) : run (step s) (k+1)=run (step (step s)) k := by
            rw [Nat.add_comm,run_add,show run (step s) 1=step (step s) by rw [run_succ,run_zero]]
          have hh := hw' 1 (by omega)
          rw [hstep' 0,run_zero] at hh
          rw [hstep'] at hy he ⊢
          apply ih n (by omega) (h₂ hh) (hp'.trans (axisParity_step _).symm) _ _ hy he
          · intro i hi
            rw [←hstep']
            exact hw' _ (by omega)
          · intro i hi
            rw [←hstep']
            exact hg' _ (by omega)

end LangtonsAnt.AxialTen.Local

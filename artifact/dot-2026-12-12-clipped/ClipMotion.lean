import ClipShadow

/-!
# Transport of the shadow witness

The ordinary table is resumed only on genuine western reentry.
A table transition may skip one intermediate state, whose longitudinal
bound already rules out reaching the target.
-/

namespace LangtonsAnt.AxialTen.Clip
open Local (Park park_flip enter_from_west)

variable {T : Table} {X B Z H : Int} {s : State} {n : Nat}

theorem parked (hp : Park T X B (shadow X B Z H s).board)
    (ha : Away X B Z H s.pos) (hc : Clear X B Z H s) (hg : Gate B Z H s) :
    Live T X B Z H (step s) := by
  by_cases hx : s.pos.1<X
  · have ho : Open X B Z H s.pos := Or.inl hx
    have hp' : Park T X B (shadow X B Z H (step s)).board := by
      rw [←shadow_step ho]
      exact park_flip (p:=s.pos) hp (Or.inl hx)
    by_cases hn : Away X B Z H (step s).pos
    · exact Or.inl ⟨hn,hp'⟩
    apply live_of_phase
    · rw [←shadow_step ho] at hp' ⊢
      exact enter_from_west (s:=shadow X B Z H s) hp' hx
    · intro _
      exact Classical.byContradiction (fun h => hn (Or.inr (Or.inr h)))
  have ho : ¬Open X B Z H s.pos := by
    unfold Open Lane
    unfold Away Lane at ha
    omega
  refine Or.inl ⟨?_,by rw [hidden_step ho]; exact hp⟩
  have hh := hop s
  by_cases he : Z<s.pos.1
  · by_cases he' : Z<(step s).pos.1
    · exact Or.inr (Or.inl he')
    · exact Or.inr (Or.inr (hg he (by omega)))
  have := hc (by omega) (by omega)
  unfold Away Lane at ha ⊢
  omega

private theorem stays (hy : Lane B H s.pos) (hc : Clear X B Z H (step s))
    (hx : X≤(step s).pos.1) (he : (step s).pos.1≤Z) :
    Lane B H (step s).pos := by
  have hh := hop s
  have := hc hx he
  unfold Lane at hy ⊢
  omega

private theorem active (hy : Lane B H s.pos) (hc : Clear X B Z H (step s))
    (hx : X≤s.pos.1) (he : (step s).pos.1≤Z) :
    Lane B H (step s).pos := by
  by_cases hx' : X≤(step s).pos.1
  · exact stays hy hc hx' he
  have hh := hop s
  unfold Lane at hy ⊢
  omega

private theorem band (hy : Lane B H s.pos) (hw : H≤10) :
    T.Band X B (shadow X B Z H s) := by
  intro _ _
  change B≤s.pos.2 ∧ s.pos.2<B+10
  unfold Lane at hy
  omega

theorem progress (h : T.Checked) (hd : X+T.width≤Z) (hw : H≤10)
    (hv : Live T X B Z H s) (hp : (X+B+1)%2=axisParity s)
    (hc : Clear X B Z H s) (hg : Gate B Z H s) (hc' : Clear X B Z H (step s)) :
    ¬Target B Z H (step s) ∧
      (Live T X B Z H (step s) ∨
        (Clear X B Z H (step (step s)) → Live T X B Z H (step (step s)))) := by
  rcases hv with ⟨ha,hdock⟩|⟨hx,hy,hv⟩
  · have hv' := parked hdock ha hc hg
    exact ⟨live_clear h hd hv',Or.inl hv'⟩
  have hb := hv.bound h
  change s.pos.1<X+T.width at hb
  have ho : Open X B Z H s.pos := Or.inr ⟨by omega,hy⟩
  have hh := hv.progress h hp (band hy hw)
  unfold Table.Progress at hh
  rw [shadow_step ho] at hh
  obtain ⟨ht,hnext⟩ := hh
  change (step s).pos.1<X+T.width at ht
  have hy' := active hy hc' hx (by omega)
  refine ⟨fun ⟨he,_⟩ => by omega,?_⟩
  rcases hnext with hnext|hnext
  · exact Or.inl (live_of_phase hnext (fun _ => hy'))
  right
  intro hc''
  have hv' := hnext (band hy' hw)
  have ho' : Open X B Z H (step s).pos := Or.inr ⟨by omega,hy'⟩
  rw [shadow_step ho'] at hv'
  have hb' := hv'.bound h
  change (step (step s)).pos.1<X+T.width at hb'
  exact live_of_phase hv' (fun hx' => stays hy' hc'' hx' (by omega))

theorem shield (h : T.Checked) (hd : X+T.width≤Z) (hw : H≤10)
    (h₀ : Live T X B Z H s) (hp : (X+B+1)%2=axisParity s)
    (hc : ∀ i, i≤n → Clear X B Z H (run s i))
    (hg : ∀ i, i<n → Gate B Z H (run s i)) : ¬Target B Z H (run s n) := by
  have walk : ∀ i, i≤n → Live T X B Z H (run s i) ∨
      (¬Target B Z H (run s i) ∧ (i<n → Live T X B Z H (run s (i+1)))) := by
    intro i hi
    induction i with
    | zero => rw [run_zero];exact Or.inl h₀
    | succ i ih =>
      rcases ih (by omega) with h₁|⟨_,h₂⟩
      · have hc' := hc (i+1) hi
        rw [run_succ] at hc'
        obtain ⟨hne,hn⟩ := progress h hd hw h₁ (hp.trans (axisParity_run s i).symm)
          (hc i (by omega)) (hg i hi) hc'
        rcases hn with hn|hn
        · left;rw [run_succ];exact hn
        right
        refine ⟨by rw [run_succ];exact hne,?_⟩
        intro hj
        have hc'' := hc (i+1+1) hj
        rw [run_succ,run_succ] at hc'' ⊢
        exact hn hc''
      · exact Or.inl (h₂ hi)
  rcases walk n (by omega) with hl|⟨hn,_⟩
  · exact live_clear h hd hl
  · exact hn

end LangtonsAnt.AxialTen.Clip

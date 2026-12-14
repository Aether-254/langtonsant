import VaultPairs

/-!
# The physical transverse range, from the start of the asserted tail

A north-facing phase exists within two copies of a (3,−3) tail:
without one, the vertical drop over 2P steps would be P instead of six.
Working from that phase gives a cyclic word in the required frame.
Shifting both endpoints by two periods brings even the earlier part
of the original tail into its certified range.
-/
namespace LangtonsAnt.RankPorts.Vault

private theorem no_north_pair (s : State)
    (h₁ : (step s).dir≠.north) (h₂ : (step (step s)).dir≠.north) :
    (step (step s)).pos.2=s.pos.2-1 := by
  have axis (q : State) : (step q).dir.horizontal = !q.dir.horizontal := by
    cases hd : q.dir <;> cases hc : q.board q.pos <;>
      simp [step,hd,hc,turn,Direction.left,Direction.right,Direction.horizontal]
  have haxis := axis (step s)
  have hm₁ : (step s).pos=move s.pos (step s).dir := rfl
  have hm₂ : (step (step s)).pos=move (step s).pos (step (step s)).dir := rfl
  rw [hm₂,hm₁]
  cases hd : (step s).dir <;> cases he : (step (step s)).dir <;>
    simp [hd,he,Direction.horizontal,move] at h₁ h₂ haxis ⊢ <;> omega

private theorem no_north_interval (s : State) (k : Nat)
    (h : ∀ j, 0<j → j≤2*k → (run s j).dir≠.north) :
    (run s (2*k)).pos.2=s.pos.2-k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j h₁ h₂ => h j h₁ (by omega))
    have ha : (step (run s (2*k))).dir≠.north := h (2*k+1) (by omega) (by omega)
    have hb : (step (step (run s (2*k)))).dir≠.north := h (2*k+1+1) (by omega) (by omega)
    have hc := no_north_pair (run s (2*k)) ha hb
    change (run s (2*k+1+1)).pos.2=(run s (2*k)).pos.2-1 at hc
    rw [show 2*(k+1)=2*k+1+1 by omega,hc,hprev]
    omega


private theorem north_phase {s : State} {T P : Nat}
    (hp : 6 < P) (h : HighwayFrom s T P (3,-3)) :
    ∃ j, 0<j ∧ j≤2*P ∧ (run s (T+j)).dir=.north := by
  apply Classical.byContradiction
  intro hn
  have hh (j : Nat) (h₁ : 0<j) (h₂ : j≤2*P) :
      (run (run s T) j).dir≠.north := by
    rw [←run_add]
    intro hd
    exact hn ⟨j,h₁,h₂,hd⟩
  have hyp := no_north_interval (run s T) P hh
  rw [←run_add,show T+2*P=T+P+P by omega] at hyp
  have h₁ := congrArg Prod.snd (h T (Nat.le_refl _)).1
  have h₂ := congrArg Prod.snd (h (T+P) (by omega)).1
  simp only at h₁ h₂
  omega

theorem southeast_range
    {s : State} {T P : Nat} (hp : 126 ≤ P)
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P (3,-3)) :
    ∃ B W : Int, W%2=0 ∧ 4*W+70 ≤ P ∧
      ∀ n, T ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W := by
  obtain ⟨j,_,hj,hd⟩ := north_phase (by omega) h
  let U := T+j
  let w : Nat → Bool := fun i => readColor s (U+i)
  have hu : HighwayFrom s U P (3,-3) := fun n hn => h n (by dsimp [U] at hn; omega)
  have hw : ConsistentWord P w := periodic_tail_consistent_at_start hf (by omega) hu
  have hdw : wordDrift P w=(3,-3) := by
    change (run s U).dir=.north at hd
    rw [show w=(fun i=>readColor s (U+i)) from rfl,UnitDiagonal.wordDrift_of_highway hu,hd]
    rfl
  let W := layerWidth P w
  have hspan : 4*W+70 ≤ (P : Int) := overhead_paired_of_minimum hw hdw hp
  let u := run s U
  let t := translate (negPoint u.pos) u
  have hstart : t.pos=(0,0) := by
    change addPoint (negPoint u.pos) u.pos=(0,0)
    apply Prod.ext <;> simp [addPoint,negPoint] <;> omega
  have hdir : t.dir=.north := hd
  have hr : readColor t=w := by
    funext i
    dsimp only [t,w]
    rw [translate_readColor]
    simp only [readColor,u,←run_add]
  have hpositions (i : Nat) :
      weight (wordPos w i)=weight (run s (U+i)).pos-weight u.pos := by
    rw [←hr,wordPos_reads hstart hdir,show t=translate (negPoint u.pos) u from rfl,translate_run,←run_add]
    change weight (addPoint (negPoint u.pos) (run s (U+i)).pos) = _
    simp only [weight,negPoint,addPoint]
    omega
  let B := botLayer P w+weight u.pos
  have hband (n : Nat) : B≤weight (run s (U+n)).pos ∧
      weight (run s (U+n)).pos≤B+W := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n<P
      · have hlo := botLayer_le_layer (w:=w) hn
        have hhi := layer_le_topLayer (w:=w) hn
        change botLayer P w≤weight (wordPos w n) at hlo
        change weight (wordPos w n)≤topLayer P w at hhi
        rw [hpositions] at hlo hhi
        dsimp [B,W,layerWidth]
        omega
      · have hk := ih (n-P) (by omega)
        have hs := congrArg weight (hu (U+(n-P)) (by omega)).1
        rw [show U+(n-P)+P=U+n by omega] at hs
        simp only [weight] at hs
        change B ≤ (run s (U+(n-P))).pos.1+(run s (U+(n-P))).pos.2 ∧ _ at hk
        unfold weight at hk ⊢
        omega

  have shift (k : Nat) (hk : T ≤ k) : weight (run s (k+P)).pos = weight (run s k).pos := by
    rw [(h k hk).1]
    unfold weight
    omega
  refine ⟨B,W,(clocks hw hdw).2,hspan,?_⟩
  intro n hn
  have hh := hband (n+P+P-U)
  rw [show U+(n+P+P-U)=n+P+P by unfold U;omega, shift _ (by omega),shift n hn] at hh
  exact hh

def transverse (v p : Point) : Int := if v.1=v.2 then p.1-p.2 else p.1+p.2

theorem physical_range
    {s : State} {T P : Nat} {v : Point} (hp : 126 ≤ P)
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1 = 3 ∨ v.1 = -3) (hy : v.2 = 3 ∨ v.2 = -3) :
    ∃ B W : Int, W%2=0 ∧ 4*W+70 ≤ P ∧ ∀ n, T ≤ n →
      B ≤ transverse v (run s n).pos ∧ transverse v (run s n).pos ≤ B+W := by
  obtain ⟨r,hr,he⟩ : ∃ r : Direction, rotatePoint r v=(3,-3) ∧
      ((∀ p, weight (rotatePoint r p) = transverse v p) ∨
       (∀ p, weight (rotatePoint r p) = -(transverse v p))) := by
    obtain ⟨x,y⟩ := v
    dsimp at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy]
    · refine ⟨.east,rfl,.inr ?_⟩
      intro p;simp [weight,rotatePoint,transverse];omega
    · exact ⟨.north,rfl,.inl (fun _ => rfl)⟩
    · refine ⟨.south,by decide,.inr ?_⟩
      intro p;simp [weight,rotatePoint,transverse];omega
    · refine ⟨.west,by decide,.inl ?_⟩
      intro p;simp [weight,rotatePoint,transverse];omega
  have hh := h.rotate r
  rw [hr] at hh
  obtain ⟨B,W,heven,hW,hb⟩ := southeast_range hp (finiteSupport_rotate hf r) hh
  have hb' (n : Nat) (hn : T ≤ n) :
      B ≤ weight (rotatePoint r (run s n).pos) ∧
      weight (rotatePoint r (run s n).pos) ≤ B+W := by
    have h₁ := hb n hn
    rw [rotate_run] at h₁
    exact h₁
  rcases he with hpos|hneg
  · exact ⟨B,W,heven,hW,fun n hn => by rw [← hpos];exact hb' n hn⟩
  · refine ⟨-B-W,W,heven,hW,?_⟩
    intro n hn
    have h₁ := hb' n hn
    rw [hneg] at h₁
    omega

end LangtonsAnt.RankPorts.Vault

import PassageFiber

/-!
# A finite slope obstruction

In a fresh crossed band where each individual column has bounded vertical
spread H, large horizontal displacements must have uniformly small average
slope, unless a recentered passage collision has already forced translation.
There is no straight-line assumption or common y range across columns.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay DiagonalStrip

variable {s : State} {A B : Int} {H N : Nat}

def stride (k H : Nat) : Nat := k*(2*H)+1

def blockHeight (k H : Nat) : Nat := 2*(H*(stride k H + 1))+1

def penalty (k H : Nat) : Nat := k*(H*(stride k H + 1))

def slopeCost (k H : Nat) : Nat :=
  penalty k H * (exceptionBound (blockHeight k H) (stride k H + 1) 0 + 1)

private theorem visit_witness {p : Point} (h : 0 < (visitTimes s p N).length) :
    ∃ i < N, (run s i).pos = p := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil (visitTimes s p N)
    (fun he => by simp [he] at h)
  exact ⟨i,mem_visitTimes.mp hi⟩

/-- A pair of observed columns sharing one visited row have vertical
separation at most 2H, even if their observation times are far apart. -/
theorem BandFibers.shared (hf : BandFibers s A B H N)
    {i j : Nat} (hi : i < N) (hj : j < N)
    (ha : A ≤ (run s i).pos.1) (hb : (run s j).pos.1 < B)
    (hle : (run s i).pos.1 ≤ (run s j).pos.1)
    (hh : HotPair s (run s i).pos.1 ((run s j).pos.1+1) 0 N) :
    ((run s j).pos.2 - (run s i).pos.2).natAbs ≤ 2*H := by
  obtain ⟨y,hy⟩ := hh
  obtain ⟨r,hr,hp⟩ := visit_witness (hy _ (Int.le_refl _) (by omega)).1
  obtain ⟨t,ht,hq⟩ := visit_witness (hy _ hle (by omega)).1
  have h₁ := hf i r hi hr ha (by omega) (by rw [hp])
  have h₂ := hf j t hj ht (by omega) hb (by rw [hq])
  rw [hp] at h₁
  rw [hq] at h₂
  simp only at h₁ h₂
  omega

/-- A stride is either paid by its horizontal length, or its starting
column is a genuine exception to the hot-pair test. -/
theorem BandFibers.slope_invoice (hf : BandFibers s A B H N)
    (h₀ : s.pos.1 < A) (he : B ≤ (run s N).pos.1)
    (k : Nat) {i j d : Nat} (hi : i < N) (hj : j < N)
    (ha : A ≤ (run s i).pos.1) (hb : (run s j).pos.1 < B)
    (hd : (run s j).pos.1 = (run s i).pos.1 + d) :
    ∃ xs : List Int, xs.Nodup ∧
      (∀ X ∈ xs, (run s i).pos.1 ≤ X ∧
        ColdColumn s N (blockHeight k H) (stride k H + 1) 0 X) ∧
      k*((run s j).pos.2 - (run s i).pos.2).natAbs ≤
        d + penalty k H * (xs.length + 1) := by
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    let L := stride k H
    have hL : 0 < L := by dsimp [L,stride];omega
    by_cases hs : d ≤ L
    · have h₁ := hf.lipschitz h₀ hi hj ha hb hd
      have h₂ := Nat.mul_le_mul_left k (Nat.le_trans h₁
        (Nat.mul_le_mul_left H (Nat.succ_le_succ hs)))
      change k*((run s j).pos.2 - (run s i).pos.2).natAbs ≤ penalty k H at h₂
      exact ⟨[],List.nodup_nil,by simp,by simp only [List.length_nil,Nat.zero_add,Nat.mul_one];omega⟩
    let X := (run s i).pos.1
    obtain ⟨e,_,he',hc⟩ := crossing_after (s:=s) (X:=X+L) (i:=0) (N:=j)
      (Nat.zero_le _) (by rw [run_zero];dsimp only [X];omega)
      (by dsimp only [X];omega)
    have hm : (run s (e+1)).pos.1 = X+L := by rw [(crossing_pose hc).1]
    have hm' : e+1 < N := by omega
    have hx : X = (run s i).pos.1 := rfl
    obtain ⟨xs,hn,hxs,hcost⟩ := ih (d-L) (by omega) (i:=e+1) hm' (by omega) (by omega)
    have ht : k*((run s j).pos.2 - (run s i).pos.2).natAbs ≤
        k*((run s j).pos.2 - (run s (e+1)).pos.2).natAbs +
        k*((run s (e+1)).pos.2 - (run s i).pos.2).natAbs := by
      rw [← Nat.mul_add]
      apply Nat.mul_le_mul_left
      omega
    by_cases hp : HotPair s X (X+↑(L+1)) 0 N
    · have hr : HotPair s (run s i).pos.1 ((run s (e+1)).pos.1+1) 0 N := by
        rw [hm,show X+↑L+1 = X+↑(L+1) by omega]
        exact hp
      have hu := hf.shared hi hm' ha (by omega) (by omega) hr
      have hh := Nat.mul_le_mul_left k hu
      have hjump : k*(2*H) < L := by dsimp [L,stride];omega
      refine ⟨xs,hn,?_,by omega⟩
      intro q hq
      obtain ⟨hl,hc⟩ := hxs q hq
      exact ⟨by omega,hc⟩
    · have hv := hf.lipschitz h₀ hi hm' ha (by omega) (d:=L) hm
      have hm₁ := Nat.mul_le_mul_left k hv
      change k*((run s (e+1)).pos.2 - (run s i).pos.2).natAbs ≤ penalty k H at hm₁
      obtain ⟨Y,hY⟩ := hf.flat h₀ (X:=X) ha (L+1) (by omega) he
      have hcold : ColdColumn s N (blockHeight k H) (stride k H + 1) 0 X :=
        ⟨X,X+↑(L+1),Y,Int.le_refl _,by omega,Int.le_refl _,by omega,hY,hp⟩
      have hnot : X ∉ xs := by
        intro hmem
        have := (hxs X hmem).1
        omega
      refine ⟨X::xs,List.nodup_cons.mpr ⟨hnot,hn⟩,?_,?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with hq | hq
        · subst q;exact ⟨by omega,hcold⟩
        · obtain ⟨hl,hh⟩ := hxs q hq
          exact ⟨by omega,hh⟩
      · rw [List.length_cons,Nat.mul_succ (penalty k H) (xs.length+1)]
        omega

theorem BandFibers.slope_bound (hf : BandFibers s A B H N)
    (h₀ : s.pos.1 < A) (he : B ≤ (run s N).pos.1) (hc : DistinctThrough s A N)
    (k : Nat) {i j d : Nat} (hi : i < N) (hj : j < N)
    (ha : A ≤ (run s i).pos.1) (hb : (run s j).pos.1 < B)
    (hd : (run s j).pos.1 = (run s i).pos.1 + d) :
    k*((run s j).pos.2 - (run s i).pos.2).natAbs ≤ d + slopeCost k H := by
  obtain ⟨xs,hn,hxs,hcost⟩ := hf.slope_invoice h₀ he k hi hj ha hb hd
  have hl := cold_column_bound_of_distinct (D:=stride k H+1) (K:=0) (H:=blockHeight k H)
    hc hn (fun X hx => ⟨Int.le_trans ha (hxs X hx).1,(hxs X hx).2⟩)
  have hm := Nat.mul_le_mul_left (penalty k H) (Nat.succ_le_succ hl)
  exact Nat.le_trans hcost (Nat.add_le_add_left hm d)

/-- A finite, if very large, geometric trigger for a confirmed translating
tail. A complete period has already passed by the observation horizon. -/
theorem BandFibers.slope_trigger (hf : BandFibers s A B H N)
    (h : FreshBand s A B N) (k : Nat) {i j d : Nat} (hi : i < N) (hj : j < N)
    (ha : A ≤ (run s i).pos.1) (hb : (run s j).pos.1 < B)
    (hd : (run s j).pos.1 = (run s i).pos.1 + d)
    (hsteep : d + slopeCost k H < k*((run s j).pos.2 - (run s i).pos.2).natAbs) :
    ∃ T P : Nat, ∃ v : Point, 0 < P ∧ T+P ≤ N ∧ 0 < v.1 ∧ HighwayFrom s T P v ∧
      ∀ t, readColor s (T+t+P) = readColor s (T+t) := by
  have hn : ¬DistinctThrough s A N :=
    fun hc => Nat.not_lt_of_ge (hf.slope_bound h.west h.crossed hc k hi hj ha hb hd) hsteep
  unfold DistinctThrough at hn
  simp only [Classical.not_forall] at hn
  obtain ⟨n,hn,X,Y,hX,hXY,hY,c,e,he⟩ := hn
  obtain ⟨T,P,hP,ht,hh,hr⟩ := finite_passage_shift (X:=X) (Y:=Y)
    (by have := h.west; omega) hXY (fun p hp => h.white p (by omega)) hY (Classical.byContradiction he)
  exact ⟨T,P,_,hP,by omega,by simp only;omega,hh,hr⟩

end LangtonsAnt.FinitePassage


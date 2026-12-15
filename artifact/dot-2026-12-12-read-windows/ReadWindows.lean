import SingleFlipReduction

/-! Checked arithmetic and pose transport for standard words presented
as overlapping aligned blocks. No finite-support premise is needed. -/
namespace LangtonsAnt.ReadWindows

theorem aligned {s : State} {U K phase : Nat} (hp : phase≤104)
    (h : ∀ k≥K, ∀ i<104, readColor s (U+104*k+phase+i)=standardColor (phase+i)) :
    ∀ n, readColor s (U+104*(K+1)+n)=standardColor n := by
  intro n
  let j := 104-phase+n
  obtain hx := Nat.mod_add_div j 104
  have hm : j%104<104 := Nat.mod_lt _ (by decide)
  have hn := h (K+j/104) (by omega) (j%104) hm
  have ht : U+104*(K+j/104)+phase+j%104=U+104*(K+1)+n := by dsimp [j] at hx; dsimp [j]; omega
  rw [←ht,hn]
  rw [standardColor_eq_certifiedColor,standardColor_eq_certifiedColor]
  have he : (phase+j%104)%104=n%104 := by dsimp [j]; omega
  simp only [certifiedColor,he]

theorem from_aligned {s : State} {T : Nat}
    (h : ∀ n, readColor s (T+n)=standardColor n) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  let u := run s T
  let z := normalize u.dir u.pos u
  have hp : z.pos=(0,0) := by
    change rotatePoint (inverseRotation u.dir) (addPoint (negPoint u.pos) u.pos)=(0,0)
    have h0 : addPoint (negPoint u.pos) u.pos=(0,0) := by
      apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega
    rw [h0,rotatePoint_zero]
  have hd : z.dir=.north := by
    change rotateDir (inverseRotation u.dir) u.dir=.north
    simpa only [rotateDir_north] using rotateDir_inverse u.dir .north
  have hc (n : Nat) : readColor z n=standardColor n := by
    rw [show readColor z n=readColor u n from normalize_readColor _ _ _ _]
    simpa only [u,readColor,←run_add] using h n
  have hh := standard_reads_highway hp hd hc
  let v := rotatePoint u.dir (-2,-2)
  have hu : StandardHighwayFrom u 0 v := by
    have he := (hh.rotate u.dir).translate u.pos
    change StandardHighwayFrom (pose u.dir u.pos z) 0 v at he
    rwa [pose_normalize] at he
  exact ⟨v,diagonal_rotated_southwest u.dir,by simpa only [u,Nat.add_zero] using hu.of_run⟩

theorem from_windows {s : State} {U K phase : Nat} (hp : phase≤104)
    (h : ∀ k≥K, ∀ i<104, readColor s (U+104*k+phase+i)=standardColor (phase+i)) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (U+104*(K+1)) v :=
  from_aligned (aligned hp h)

#print axioms aligned
#print axioms from_aligned
#print axioms from_windows
end LangtonsAnt.ReadWindows

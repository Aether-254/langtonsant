import Round63Core
import DiagonalReturnOrder

namespace Round64
open LangtonsAnt LangtonsAnt.DiagonalMultipleLanes LangtonsAnt.DiagonalReturnOrder

-- No modular wrap can manufacture an additional edge in this coordinate window.
theorem modular_adjacency (m x y dx : Int) (hm : 5 ≤ m)
    (hx : -1 ≤ x ∧ x ≤ 2) (hy : -1 ≤ y ∧ y ≤ 2)
    (hd : -1 ≤ dx ∧ dx ≤ 1) :
    (x + dx - y) % m = 0 ↔ x + dx = y := by
  constructor
  · intro h
    have hb : -4 ≤ x + dx - y ∧ x + dx - y ≤ 4 := by omega
    by_cases hn : 0 ≤ x + dx - y
    · have he := Int.emod_eq_of_lt hn (show x + dx - y < m by omega)
      omega
    · have he := Int.emod_eq_of_lt (show 0 ≤ x + dx - y + m by omega)
        (show x + dx - y + m < m by omega)
      have hz : (x + dx - y + m) % m = 0 := by simp [h]
      omega
  · intro h
    simp [h]

theorem succ_four_bound (P a b c d : Nat) (ha : a < P)
    (h1 : Drift.succ P a = b) (h2 : Drift.succ P b = c)
    (h3 : Drift.succ P c = d) (h4 : Drift.succ P d = a) : P ≤ 4 := by
  simp only [Drift.succ, UnitDiagonalMatching.succ] at *
  have hb : b < P := h1 ▸ Nat.mod_lt _ (by omega)
  have hc : c < P := h2 ▸ Nat.mod_lt _ (by omega)
  have hd : d < P := h3 ▸ Nat.mod_lt _ (by omega)
  have step (i : Nat) (hi : i < P) : (i+1)%P = i+1 ∨ (i+1=P ∧ (i+1)%P = 0) := by
    by_cases h : i+1 < P
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · have : i+1=P := by omega
      simp [this]
  have sa := step a ha
  have sb := step b hb
  have sc := step c hc
  have sd := step d hd
  omega

-- A precise conditional interface: local events must actually embed into
-- the repository's phase successor. This is not assumed from port counts alone.
theorem C_excluded (t : Round63.Table) (P : Nat) (phase : Nat → Nat → Nat)
    (hP : 4 < P) (hlt : phase 0 0 < P)
    (transport : ∀ i k j l, Round63.step t i k j l = true →
      Drift.succ P (phase i k) = phase j l)
    (h : Round63.coverC t = true) : False := by
  simp only [Round63.coverC, Bool.and_eq_true] at h
  have := succ_four_bound P (phase 0 0) (phase 2 0) (phase 11 0) (phase 4 0)
    hlt (transport _ _ _ _ h.1.1.1) (transport _ _ _ _ h.1.1.2)
    (transport _ _ _ _ h.1.2) (transport _ _ _ _ h.2)
  omega

-- UpperReturn uses ports, not visit ranks; keep those lookups explicit.
theorem upperReturn_rank_contradiction {m P n j i : Nat} {w : Nat → Bool} {r : Int}
    (hc : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (h : UpperReturn m P w n r j i)
    (hout : (UnitDiagonal.trueIdx (UnitDiagonal.beta
      (laneAlpha m P w (topLayer P w - (n : Int)) r) (decide (n % 2 = 1))))[j]? = some 1)
    (hin : (UnitDiagonal.trueIdx
      (laneAlpha m P w (topLayer P w - (n : Int)) r))[i]? = some 0) : False := by
  obtain ⟨k, hk, hk'⟩ := upperReturn_zeroReturn hc hm hd h
  rw [hout] at hk
  rw [hin] at hk'
  have := Option.some.inj hk
  have := Option.some.inj hk'
  omega

-- Geometry sufficient to construct the formal four-step UpperReturn.
theorem upperReturn_of_four {m P n j i : Nat} {w : Nat → Bool} {r : Int}
    (p : ContinuousPhasePath P 4)
    (hstart : p.pos w 0 = laneCell (topLayer P w - (n : Int)) r)
    (hret : p.pos w 4 = p.pos w 0)
    (h1 : layer (p.pos w 0) < layer (p.pos w 1))
    (h2 : layer (p.pos w 0) < layer (p.pos w 2))
    (h3 : layer (p.pos w 0) < layer (p.pos w 3))
    (hout : (UnitDiagonal.trueIdx (laneBeta m P w (topLayer P w - (n : Int)) r))[j]? =
      some (Drift.stableRank P w (p.phase 0)))
    (hin : (UnitDiagonal.trueIdx (laneAlpha m P w (topLayer P w - (n : Int)) r))[i]? =
      some (Drift.stableRank P w (p.phase 4))) : UpperReturn m P w n r j i := by
  refine ⟨4, p, by omega, hstart, hret, ?_, hout, hin⟩
  intro k hk hkl
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with h | h | h <;> subst k <;> assumption

-- Coverage is unconditional in the explicitly enumerated 12-cell domain.
-- This connects the actual B event ranks to a lifted physical path, without
-- pretending a balanced abstract table automatically supplies that path.
theorem B_lifted_excluded {m P : Nat} {w : Nat → Bool}
    (t : Round63.Table) (hb : Round63.coverB t = true)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (realize : Round63.upperReturn4 t 4 1 0 2 2 0 11 0 0 = true →
      ∃ p : ContinuousPhasePath P 4,
        p.pos w 4 = p.pos w 0 ∧
        (∀ k, 0 < k → k < 4 → layer (p.pos w 0) < layer (p.pos w k)) ∧
        Drift.stableRank P w (p.phase 0) = 1 ∧
        Drift.stableRank P w (p.phase 4) = 0) : False := by
  obtain ⟨p, hret, hside, hstart, hend⟩ := realize (Round63.B_is_strict t hb)
  have hr := Drift.path_firstReturn_rank p hd (diagDrift_ne_zero hm) (by omega) hret
    (by
      intro k hk hkl he
      have hl := hside k hk hkl
      rw [he] at hl
      omega)
  omega

-- The two transport premises remain visible: deriving them from a word is
-- a separate task, as is proving that its restriction belongs to allTables.
theorem core_excluded (t : Round63.Table) (hdom : t ∈ Round63.allTables)
    (law : Round63.StrictLaw4 t) (P : Nat) (phase : Nat → Nat → Nat)
    (hP : 4 < P) (hlt : phase 0 0 < P)
    (transport : ∀ i k j l, Round63.step t i k j l = true →
      Drift.succ P (phase i k) = phase j l) : False := by
  have h := (List.all_eq_true.mp Round63.coverage60) t hdom
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Round63.B_violates_strict t h law
  · exact C_excluded t P phase hP hlt transport h

end Round64
#print axioms Round64.modular_adjacency
#print axioms Round64.succ_four_bound
#print axioms Round64.C_excluded
#print axioms Round64.upperReturn_rank_contradiction
#print axioms Round64.upperReturn_of_four
#print axioms Round64.core_excluded
#print axioms Round64.B_lifted_excluded

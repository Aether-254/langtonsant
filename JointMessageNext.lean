import JointMessageCell
/-
Pairs of joints at free distances, part 4: the board after a block is a board of the next block.
Core library only, no `native_decide`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace JointMessage
open Langton hiding bd Rel bd_out
open JointChain

/-- rows, one line stays above the pairs: `p` periods are used up at `y2`, `q` are added at `y3` -/
theorem hYs {F F' : Fam} (hF : Std F) (hF' : Std F') (hp : F.p2 = 4) (hp' : F'.p2 = 4) {K K' K0 : Par} {B p q : Nat} {s : Int}
    (hs : s = 4 * q) (hq : q = 2 ∨ q = 16) (e2 : F'.y2 + s = F.y2 + 4 * p) (e3 : F'.y3 + s = F.y3 + 4 * p) (h2 : 92 ≤ F.y2) (h2' : 92 ≤ F'.y2)
    (b1 : K'.b1 = K.b1 + 2 * q) (b2 : K.b2 = B + p) (b2' : K'.b2 = B) (b3 : K'.b3 = K.b3 + q)
    (c1 : K0.b1 = 2 * q) (c2 : K0.b2 = 0) (c3 : K0.b3 = q) (b : Int) :
    ∃ δ, GY F K b = g F.y2 4 p δ ∧ GY F' K' (b + s) = GY F' K0 (δ + s) := by
  have o3 := hF.ok.2.2.1; have o3' := hF'.ok.2.2.1
  simp only [GY, hF.y1, hF'.y1, hp, hp', b1, b2, b2', b3, c1, c2, c3, g_zero]
  rw [move1 K.b1 (2 * q) (r := q) (by omega) (by omega)]
  generalize g (-28) 4 K.b1 b = w
  refine ⟨g (F'.y3 + s) 4 K.b3 (g (F'.y2 + s) 4 B w), ?_, ?_⟩
  · rw [e2, e3]
    have e : g F.y2 4 (B + p) w = g F.y2 4 p (g (F.y2 + 4 * p) 4 B w) := by unfold g; (repeat' split) <;> omega
    rw [e]
    have hv : g (F.y2 + 4 * p) 4 B w < F.y2 + 4 * p ∨ F.y2 + 4 * p ≤ g (F.y2 + 4 * p) 4 B w := by omega
    generalize g (F.y2 + 4 * p) 4 B w = v at *
    unfold g; (repeat' split) <;> omega
  · by_cases hz : w < s - 28
    · rw [g_low (c := F'.y2 + s) B (by omega), g_low (c := F'.y3 + s) K.b3 (by omega)]
      have := low1 (2 * q) (s := s) (by omega) (by omega) hz
      rw [g_low (c := F'.y2) _ (by omega), g_low (c := F'.y3) _ (by omega), g_low (c := F'.y3) _ (by omega)]
    · have hv : s - 28 ≤ g (F'.y2 + s) 4 B w := g_ge p4 _ (by omega) (by omega)
      have hu : s - 28 ≤ g (F'.y3 + s) 4 K.b3 (g (F'.y2 + s) 4 B w) := g_ge p4 _ hv (by omega)
      rw [high1 (2 * q) (by omega) (by omega), high1 (2 * q) (by omega) (by omega), g_shift, g_shift, g_shift, g_add p4]

/-- the pair of rows for the regular blocks at the end -/
theorem hYz {F : Fam} (hF : Std F) (hp : F.p2 = 4) (hy : F.y2 = 112) {K K' K0 : Par} {B : Nat} (h1 : K'.b1 = K.b1 + 4) (h2 : K.b2 = B + 2) (h2' : K'.b2 = B + 2)
    (h3 : K.b3 = 0) (h3' : K'.b3 = 0) (c1 : K0.b1 = 4) (c2 : K0.b2 = 2) (c3 : K0.b3 = 0) (b : Int) :
    ∃ δ, GY F K b = g F.y2 4 2 δ ∧ GY F K' (b + 8) = GY F K0 (δ + 8) := by
  simp only [GY, hF.y1, hp, hy, h1, h2, h2', h3, h3', c1, c2, c3, g_zero]
  rw [move1 K.b1 4 (r := 2) (by omega) (by omega)]
  generalize g (-28) 4 K.b1 b = w
  refine ⟨g 120 4 B w, ?_, ?_⟩
  · unfold g; (repeat' split) <;> omega
  · by_cases hz : w < -20
    · rw [g_low (c := 120) B (by omega)]
      have := low1 4 (s := 8) (by omega) (by omega) (show w < 8 - 28 by omega)
      rw [g_low (c := 112) _ (by omega), g_low (c := 112) _ (by omega)]
    · have hv : -20 ≤ g 120 4 B w := g_ge p4 _ (by omega) (by omega)
      rw [high1 4 (by omega) (by omega), high1 4 (by omega) (by omega), g_shift, g_shift,
        show (112 : Int) + 8 = 120 from rfl, g_add p4]

/-- in the rows between the lines `y1` and `y2` nothing is inserted -/
theorem GY_id {F : Fam} (h : Std F) (hp : F.p2 = 4) (K : Par) {b : Int} (h0 : 20 ≤ F.y2) :
    (-28 ≤ GY F K b ∧ GY F K b < F.y2 - 4) ∨ (-28 ≤ b - sY K ∧ b - sY K < F.y2 - 4) → GY F K b = b - sY K := by
  have h4 := h.ok.2.2.1
  simp only [GY, sY, h.y1, hp] at *
  have m : (-28 ≤ g (-28) 4 K.b1 b ∧ g (-28) 4 K.b1 b = b - K.b1 * 4) ∨ (g (-28) 4 K.b1 b < -28 ∧ b - K.b1 * 4 < -28) := by
    unfold g; (repeat' split) <;> omega
  generalize g (-28) 4 K.b1 b = w at *
  intro hh
  by_cases hz : w < F.y2 - 4
  · rw [g_low (c := F.y2) _ (by omega), g_low (c := F.y3) _ (by omega)] at *; omega
  · have h5 : F.y2 - 4 ≤ g F.y2 4 K.b2 w := g_ge p4 _ (by omega) (by omega)
    have h6 : F.y2 - 4 ≤ g F.y3 4 K.b3 (g F.y2 4 K.b2 w) := g_ge p4 _ h5 (by omega)
    omega

/-- One block of laps and the change to the next block. With `r0 = some r` the pair in row `r` becomes a part of the
base board; without, all pairs move on. -/
theorem Rp.next {CN : Nat} {F F' : Fam} (hF : Std F) (hF' : Std F') (hp : F.p2 = 4) (hp' : F'.p2 = 4) (hy : 92 ≤ F.y2) (hy' : 92 ≤ F'.y2)
    {D N N1 D' N' p' d' m : Nat} {l : List It} {lo top s : Int}
    (G : Good F D l (24, 0, 0, 1) (24 + s, s, 0, 1) N 41680 0 N1 p' d') (hU : Ups F l lo top) (hu : ups l = uu m) (hC : Pat CN)
    (hlo : -28 ≤ lo) (hlo' : lo ≤ F.y2 - 4) (ht : top - 6 ≤ F.y2) (hm : 8 * (m : Int) + 9 ≤ lo) (hs : s = 8 * m)
    {K K' K0 : Par} (a1 : K'.a1 = K.a1 + 2 * m) (a2 : K'.a2 = K.a2 + m) (b1 : K'.b1 = K.b1 + 4 * m) (k1 : K0.a1 = 2 * m) (k2 : K0.a2 = m)
    {ly : Int → Int} (hY : ∀ b, ∃ δ, GY F K b = ly δ ∧ GY F' K' (b + s) = GY F' K0 (δ + s))
    {rs rest : List Int} {r0 : Int}
    (hr : (rs = rest ∧ ∀ a b, cell0 D N1 D' N' a (ly b) (GX F' K0 (a + s)) (GY F' K0 (b + s)) = true) ∨
      (rs = r0 :: rest ∧ r0 = s + 22 ∧ r0 + 46 ≤ F.y2 ∧ entb D' N' CN = true ∧
        ∀ a b, cellM D N1 D' N' r0 a (ly b) (GX F' K0 (a + s)) (GY F' K0 (b + s)) = true))
    {ox oy : Int} {t : State} (hP : Pairs lo (top + 4 * K.b2) rs) (h : Rp CN F D N K rs ox oy t) :
    foll (turns F l K rs) t ∧ Rp CN F' D' N' K' (rest.map (· - s)) (ox - s) (oy - s) (run (turns F l K rs).length t) := by
  obtain ⟨b1', b2', b3', b4'⟩ := h.block hF hp G hU hu hC hlo hlo' ht hm hP
  have eX : sX K' = sX K + 2 * s := by simp only [sX, a1, a2]; omega
  have eY : sY K' = sY K + 2 * s := by simp only [sY, b1]; omega
  have sub : ∀ r ∈ rest, r ∈ rs := by
    rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact fun r h => h
    · exact fun r h => List.mem_cons_of_mem _ h
  have gk : ∀ a, GX F (KK K m) (a + 8 * m) = GX F' K' (a + s) := by
    intro a; rw [GX_F hF hF', GX_K F' (K := KK K m) (K' := K') a1.symm a2.symm, hs]
  have gl : ∀ a, -77 ≤ GX F K a ↔ -77 ≤ GX F' K' (a + s) := by
    intro a; rw [← gk, ← hs]; exact GX_left hF K a s m hs
  refine ⟨b1', ?_, ?_, ?_⟩
  · rw [b2', eX, eY]; exact q4 (by simp only []; omega) (by simp only []; omega)
  · intro a' b' hc' hd
    obtain ⟨a, rfl⟩ : ∃ a, a' = a + s := ⟨a' - s, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, b' = b + s := ⟨b' - s, by omega⟩
    rw [show a + s + (ox - s) = a + ox by omega, show b + s + (oy - s) = b + oy by omega]
    have hc2 : (∀ r ∈ rest, ¬ Win r (b - sY K)) ∨ GX F K a < -77 := by
      rcases hc' with h1 | h1
      · left; intro r hr hw
        refine h1 (r - s) (List.mem_map.2 ⟨r, hr, rfl⟩) ?_
        unfold Win at *; omega
      · right; have := gl a; omega
    -- all other squares
    have key : ((∀ r ∈ rs, ¬ Win r (b - sY K)) ∨ GX F K a < -77) →
        (∀ v, GY F K b = ly v → cell0 D N1 D' N' (GX F K a) (ly v) (GX F' K0 (GX F K a + s)) (GY F' K0 (v + s)) = true) →
        (run (turns F l K rs).length t).black (a + ox) (b + oy) = bd N' (GX F' K' (a + s)) (GY F' K' (b + s)) := by
      intro h1 h2
      obtain ⟨u, u1, u2, -⟩ := hX hF hF' (n := 2 * m) (m := m) (s := s) (by omega) (by omega) a1 a2 k1 k2 a
      obtain ⟨v, v1, v2⟩ := hY b
      have c := h2 v v1
      rw [u1] at c
      rw [u2, v2] at hd ⊢
      simp only [cell0, hd, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at c
      rw [b3' a b h1 (by rw [u1, v1]; exact c.1), u1, v1]; exact c.2
    rcases hr with ⟨rfl, hc⟩ | ⟨rfl, r1, r2, hE, hc⟩
    · exact key hc2 fun v _ => hc _ v
    · by_cases hw : Win r0 (b - sY K) ∧ -77 ≤ GX F K a
      · -- the pair that enters the base board
        obtain ⟨hw, ha⟩ := hw
        have ha' := (gl a).1 ha
        have ey : GY F' K' (b + s) = (b - sY K - r0) + 22 := by
          unfold Win at hw
          rw [GY_id hF' hp' K' (by omega) (.inr (by omega))]; omega
        rw [ey] at hd ⊢
        rw [b4' r0 (List.mem_cons_self ..) a b hw ha, gk, entb_spec hE _ _ ha' (by unfold Win at hw; omega) (by unfold Win at hw; omega) hd]
        congr 1
        by_cases hx : -30 ≤ a + s - sX K'
        · rw [GX_id hF' K' (a + s) (.inr hx)]; congr 1; omega
        · have : ¬ -30 ≤ GX F' K' (a + s) := fun h' => hx (by have := GX_id hF' K' (a + s) (.inl h'); omega)
          have e1 : Ex (a - sX K - r0) (b - sY K - r0) = false := by rw [Bool.eq_false_iff]; intro h; have := Ex_spec h; omega
          have e2 : Ex (GX F' K' (a + s) - 22) (b - sY K - r0) = false := by rw [Bool.eq_false_iff]; intro h; have := Ex_spec h; omega
          rw [e1, e2]
      · refine key ?_ fun v hv => cell0_of (hc _ v) fun hg => hw ⟨?_, hg.1⟩
        · rcases hc2 with h1 | h1
          · by_cases h2 : Win r0 (b - sY K)
            · right; have : ¬ -77 ≤ GX F K a := fun h => hw ⟨h2, h⟩
              omega
            · left; intro r hr
              rcases List.mem_cons.1 hr with rfl | hr
              · exact h2
              · exact h1 r hr
          · exact .inr h1
        · have := GY_id hF hp K (b := b) (by omega) (.inl (by omega))
          unfold Win; omega
  · intro r' hr' a' b' hw ha
    obtain ⟨r, hr1, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨a, rfl⟩ : ∃ a, a' = a + s := ⟨a' - s, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, b' = b + s := ⟨b' - s, by omega⟩
    have := b4' r (sub r hr1) a b (by unfold Win at *; omega) ((gl a).2 ha)
    rw [show a + s + (ox - s) = a + ox by omega, show b + s + (oy - s) = b + oy by omega, this, gk]
    congr 2 <;> omega
end JointMessage

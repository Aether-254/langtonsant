import SignYieldPattern

/-!
# Every read limit, every offset, one bounded correction

The time cutoff for the source still depends on the requested
window length. A limit's own origin can use a shifted phase.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles

open Bilateral Bilateral.Active Limit Limit.Age

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

noncomputable def fee (s : State) (P W t : Nat) :=
  pattern s P t W - quota s P t W

structure Law (s : State) (P W : Nat) : Prop where
  squeeze : ∀ t n, quota s P t n ≤ pattern s P t n ∧
    pattern s P t n ≤ quota s P t n + W
  exact : ∀ t n, W≤n → pattern s P t n = quota s P t n + fee s P W t

theorem law (h : Stable s P) (hp : 0<P) (hb : ∀ t d, Line s P t d → d≤W) :
    Law s P W := by
  obtain ⟨z,hz⟩ := Limit.each s hp
  have hh : ∀ t n, Fit s P W z 0 t n := limit_windows h hz hb
  have eq (t n : Nat) : size z t n = pattern s P t n := by
    simpa only [Nat.zero_add] using limit_pattern h hz t n
  constructor
  · intro t n
    simpa only [Nat.zero_add,eq] using And.intro (hh t n).lower (hh t n).upper
  intro t n hn
  obtain ⟨d,rfl⟩ := Nat.le.dest hn
  have ha := (hh t (W+d)).add (Nat.le_refl W)
  have hl := (hh t W).lower
  simp only [Nat.zero_add,eq] at ha hl
  have hx : quota s P t (W+d) = quota s P t W + quota s P (t+W) d :=
    split (Mark s P) t W d
  unfold fee
  omega

theorem Law.bounded (h : Law s P W) (t : Nat) : fee s P W t ≤ W := by
  have := (h.squeeze t W).2
  unfold fee
  omega

theorem phase_fee (s : State) (W : Nat) (he : t%P=r%P) :
    fee s P W t = fee s P W r := by
  unfold fee
  rw [pattern_shift s he,aligned he]

theorem Law.period (h : Law s P W) (t : Nat) (hn : W≤n) :
    pattern s P t (n+P) = pattern s P t n + rate s P := by
  rw [h.exact _ _ (by omega),h.exact _ _ hn,advance]
  omega

theorem Law.whole (h : Law s P W) (t : Nat) (hn : W≤m*P) :
    pattern s P t (m*P) = m*rate s P + fee s P W t := by
  rw [h.exact _ _ hn,blocks]

theorem shape (h : Stable s P) (hp : 0<P) :
    ∃ W, Law s P W ∧
    (∀ z, Cluster s z → ∃ r, r<P ∧ ∀ a n, size z a n = pattern s P (r+a) n) ∧
    (∀ n, ∃ B, ∀ a, B≤a → size s a n = pattern s P a n) := by
  obtain ⟨W,hw⟩ := width s P
  refine ⟨W,law h hp hw,?_,window_pattern h hp⟩
  intro z hz
  obtain ⟨r,hr⟩ := Limit.label hp hz
  exact ⟨r,hr.1,limit_pattern h hr⟩

theorem limit_floor (h : Stable s P) (hp : 0<P) (hz : Cluster s z) (a b n : Nat) :
    quota s P a n ≤ size z b n + (P-1) := by
  obtain ⟨W,hw⟩ := width s P
  obtain ⟨r,hr⟩ := Limit.label hp hz
  have := (limit_windows h hr hw b n).lower
  have := offset hp s (r+b) a n
  omega

theorem late_floor (h : Stable s P) (hp : 0<P) (n : Nat) :
    ∃ B, ∀ b, B≤b → ∀ a, quota s P a n ≤ size s b n + (P-1) := by
  obtain ⟨W,hw⟩ := width s P
  obtain ⟨B,hb⟩ := finite_windows h hp hw n
  refine ⟨B,?_⟩
  intro b hb' a
  have hx := (hb b hb').lower
  rw [Nat.zero_add] at hx
  have := offset hp s b a n
  omega

end LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles

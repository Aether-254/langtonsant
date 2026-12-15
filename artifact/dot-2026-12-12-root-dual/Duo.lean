import DuoCert
import DuoSamples
import DuoPhase

/-!
# Exact two-site affine offsets and prefix horizons

All upper bounds are for arbitrary boards and orientations. The
reverse inequalities already hold on the displayed finite test
families. At the slope 5/24 the prefix claim uses a strict test.
-/

namespace LangtonsAnt.RangePower.Root.Duo
open Phase (inside)

variable {a b K n c L : Nat}

theorem window (s : State) (p q : Point) (T n : Nat) :
    24*inside [p,q] (run s T) n≤5*n+toll p q :=
  (envelope_of checked p q _ _).2.2.2.1

theorem exact_pair (ha : 5*a≤24*b) :
    Adaptive.Valid 2 a b K ↔ offset a b≤K := by
  refine ⟨?_,affine_of checked ha⟩
  intro h
  exact necessary fun s _ _ q _ => h s [O,q] (by simp)

theorem exact_side (ha : 5*a≤24*b) :
    (∀ s, Canonical s → FiniteSupport s.board → ∀ q, Side q →
      ∀ n, a*inside [O,q] s n≤b*n+K) ↔ offset a b≤K :=
  ⟨necessary,fun hk s _ _ q _ => (exact_pair ha).mpr hk s [O,q] (by simp)⟩

theorem exact_off (ha : 5*a≤24*b) :
    (∀ p q, Off p q → ∀ s n, a*inside [p,q] s n≤b*n+K) ↔ offCost a b≤K := by
  refine ⟨fun h => off_needed (fun s _ _ => h O (1,-1) ?_ s),
    fun hk _ _ he => off_of checked ha hk he⟩
  unfold Off
  decide

theorem exact_diag (ha : 5*a≤24*b) :
    (∀ s, Canonical s → FiniteSupport s.board →
      ∀ n, a*inside [O,(1,-1)] s n≤b*n+K) ↔ offCost a b≤K := by
  refine ⟨off_needed,fun hk s _ _ => (exact_off ha).mpr hk O (1,-1) ?_ s⟩
  unfold Off
  decide

theorem exact_far (ha : 5*a≤24*b) :
    (∀ p q, Far p q → ∀ s n, a*inside [p,q] s n≤b*n+K) ↔ farCost a b≤K := by
  refine ⟨fun h => far_needed (fun s _ _ => h O (2,-1) ?_ s),
    fun hk _ _ he => far_of checked ha hk he⟩
  unfold Far
  decide

theorem exact_knight (ha : 5*a≤24*b) :
    (∀ s, Canonical s → FiniteSupport s.board →
      ∀ n, a*inside [O,(2,-1)] s n≤b*n+K) ↔ farCost a b≤K := by
  refine ⟨far_needed,fun hk s _ _ => (exact_far ha).mpr hk O (2,-1) ?_ s⟩
  unfold Far
  decide

theorem base : Adaptive.Valid 2 24 5 134 :=
  (exact_pair (by decide)).mpr (by decide)

theorem strict_uniform : Adaptive.Uniform 2 24 5 :=
  (Adaptive.affine_iff (by decide)).mpr ⟨134,base⟩

theorem profile_exact (hd : 5*L<24*c) :
    (∃ p q s, Pace p q s c L n) ↔ n≤deadline c L :=
  horizon_of checked samples hd

theorem profile_finite (hd : 5*L<24*c) :
    (∃ s q, Canonical s ∧ FiniteSupport s.board ∧ Side q ∧ Pace O q s c L n) ↔
      n≤deadline c L := by
  refine ⟨?_,horizon_lower samples hd⟩
  rintro ⟨s,q,_,_,_,h⟩
  exact (profile_exact hd).mp ⟨_,_,_,h⟩

theorem exact_peak : (∃ p q s, Peak p q s n) ↔ n≤143 :=
  peak_of checked samples

theorem peak_finite :
    (∃ s q, Canonical s ∧ FiniteSupport s.board ∧ Side q ∧ Peak O q s n) ↔ n≤143 := by
  refine ⟨?_,peak_lower samples⟩
  rintro ⟨s,q,_,_,_,h⟩
  exact exact_peak.mp ⟨_,_,_,h⟩

theorem quarter : (∃ p q s, Pace p q s 1 4 n) ↔ n≤68 := by
  rw [profile_exact (by decide),show deadline 1 4=68 by decide]

theorem fifth_above : (∃ p q s, Pace p q s 21 100 n) ↔ n≤142 := by
  rw [profile_exact (by decide),show deadline 21 100=142 by decide]

theorem same_class {p q : Point} (h : Phase.hue p=Phase.hue q) (s : State) (n : Nat) :
    24*inside [p,q] s n≤20*Phase.freq (Phase.hue p) s n+45 :=
  HueClock.tight checked rfl h.symm s n

theorem escape (A : List Point) (s : State) (n : Nat) :
    (12-A.length)*(n-48)≤24*Phase.outside A s n :=
  HueClock.escape_of checked A s n

theorem at_eleven {A : List Point} (h : A.length≤11) (s : State) (n : Nat) :
    n≤24*Phase.outside A s n+48 := by
  have ht := Nat.le_trans (Nat.mul_le_mul_right _ (show 1≤12-A.length by omega))
    (escape A s n)
  omega

end LangtonsAnt.RangePower.Root.Duo

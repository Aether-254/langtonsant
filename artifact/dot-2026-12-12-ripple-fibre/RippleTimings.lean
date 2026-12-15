import RipplePrimitive

/-!
# Reading first-visit times back from the exact decision lengths

For arbitrary finite initial support, every sufficiently late new
query corresponds to a sharp key threshold, and every such threshold
corresponds to a new query. Consequently any translating tail has a
positive integral growth clock, and the standard profile specializes
to the checked set of 22 offsets.
-/
namespace LangtonsAnt.Ripple.Fibre

variable {a : State} {P K M U : Nat}

theorem late_reads (ha : Light a M) :
    ∃ T, ∀ i, T≤i → (Fresh a (i+1) ↔ ∃ m, M≤m ∧ Threshold a m (i+3)) := by
  obtain ⟨N,c,hN⟩ := fixed ha.finite
  obtain ⟨Q,hQ⟩ := false_cost ha.finite M
  obtain ⟨R,hR⟩ := first_seen a 1
  refine ⟨N+Q+R,?_⟩
  intro i hi
  rw [Nat.add_comm i 1,hR i (by omega),←counted]
  change volume (step a) (i+1)=volume (step a) i+1 ↔ _
  have hh := hN i (by omega)
  have he := hN (i+1) (by omega)
  constructor
  · intro h
    have hg : M<rival a i := hQ i (by omega)
    have ht : Turns a (rival a i) i := ⟨Nat.le_refl _,by omega⟩
    exact ⟨_,Nat.le_of_lt hg,ht.threshold (fit ha (Nat.le_of_lt hg))⟩
  · rintro ⟨m,hm,ht⟩
    have h₁ := ht.price (fit ha hm) i
    have h₂ := ht.price (fit ha hm) (i+1)
    by_cases hf : Fresh (step a) i
    · exact (counted _ _).mpr hf
    · have := (retained _ _).mpr hf
      omega

theorem growth_cap (a : State) (n d : Nat) : volume a (n+d)≤volume a n+d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [show n+d.succ=n+d+1 by omega]
    by_cases h : Fresh a (n+d)
    · rw [(counted _ _).mpr h];omega
    · rw [(retained _ _).mpr h];omega

theorem rate_bounds (hf : FiniteSupport a.board) (hp : 0<P)
    (h : Clock a P K) : 0<K ∧ K≤P := by
  constructor
  · obtain ⟨N,hN⟩ := ((inverse hf).mp h).every
    obtain ⟨i,hi⟩ := false_cost hf (rival a N)
    have h₁ : rival a N<rival a i := hi i (Nat.le_refl _)
    have h₂ : i≤N+P*i := Nat.le_trans (Nat.le_mul_of_pos_left i hp) (by omega)
    have h₃ := mono (a:=a) h₂
    have h₄ := hN N (Nat.le_refl _) i
    by_cases he : K=0
    · rw [he,Nat.zero_mul] at h₄;omega
    · omega
  · obtain ⟨T,hT⟩ := (observed hf).mp h
    have := growth_cap a T P
    have := hT T (Nat.le_refl _)
    omega

theorem from_reads (hf : FiniteSupport a.board) (hp : 0<P)
    (h : ∀ n, U≤n → readColor a (n+P)=readColor a n) :
    ∃ K, 0<K ∧ K≤P ∧ Clock a P K := by
  obtain ⟨K,hK⟩ := translated h
  have hc := (observed hf).mpr hK
  exact ⟨K,(rate_bounds hf hp hc).1,(rate_bounds hf hp hc).2,hc⟩

theorem standard_profile (h : EventuallyStandard a) :
    ∃ T, ∀ k j : Nat, j<104 →
      (Fresh a (T+104*k+j) ↔ 86+j ∈ Garden.timetable) := by
  obtain ⟨U,hU⟩ := standard_tail h
  obtain ⟨N,hN⟩ := common_fresh (a:=a) (U:=U) (b:=Garden.stem) (V:=0) hU
  refine ⟨U+86+104*N,?_⟩
  intro k j hj
  have hn := hN (86+j+104*(N+k)) (by omega)
  rw [Nat.zero_add,repeats _ (by omega),hits _ (by omega) (by omega)] at hn
  rw [show U+86+104*N+104*k+j=U+(86+j+104*(N+k)) by omega]
  exact hn

end LangtonsAnt.Ripple.Fibre

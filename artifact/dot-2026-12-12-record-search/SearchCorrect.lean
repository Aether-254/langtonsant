import SearchScan

/-! Correctness for arbitrary finite cutoffs and for the full width
question. A smaller proven read-period cap can be supplied separately. -/

namespace LangtonsAnt.DiagonalStrip.Fresh.Search
open RootWord

def Witness (W k : Nat) (a : Node) (b : List Bool) : Prop :=
  (∃ z, b = a.rev.reverse ++ z ∧ z.length ≤ k) ∧ accept W b = true ∧ quickMatch b = false

variable {W L k : Nat} {a : Node} {b : List Bool}

theorem Witness.up {c : Bool} (h : Witness W k (advance a c) b) : Witness W (k+1) a b := by
  obtain ⟨⟨z,hz,hk⟩,ha,hm⟩ := h
  refine ⟨⟨c::z,?_,Nat.succ_le_succ hk⟩,ha,hm⟩
  simpa only [advance,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using hz

theorem hit_some (h : hit W a = some b) : Witness W k a b := by
  unfold hit at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hh
      have he := Option.some.inj h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at hh
      exact ⟨⟨[],by simp only [List.append_nil,he],Nat.zero_le _⟩,by rw [← he]; exact hh.1,
        by rw [← he]; exact hh.2⟩
    · contradiction
  · contradiction

theorem scan_some (h : scan W k a = some b) : Witness W k a b := by
  induction k generalizing a with
  | zero => exact hit_some h
  | succ k ih =>
    rw [scan] at h
    split at h
    · cases hh : hit W a with
      | some c =>
        rw [hh] at h
        have he : some c = some b := h
        exact hit_some (hh.trans he)
      | none =>
        rw [hh] at h
        cases he : known a.pos a.seen with
        | some x =>
          rw [he] at h
          exact (ih (a := advance a x) h).up
        | none =>
          rw [he] at h
          cases hf : scan W k (advance a false) with
          | some c =>
            rw [hf] at h
            have hc : some c = some b := h
            exact (ih (hf.trans hc)).up
          | none =>
            rw [hf] at h
            exact (ih (a := advance a true) h).up
    · contradiction

/-- Use scalar arithmetic for the old cap: its original definition is
a list length and must not be evaluated by materializing that list. -/
def numericCap (W : Nat) : Nat :=
  if W = 10 then 69560924271481843200
  else min (periodCap W)
    (signatureCount (W+1) (twoWallEntryBound W) * twoWallColumnVisitBound W)

theorem numericCap_eq (W : Nat) : numericCap W = searchCap W := by
  unfold numericCap
  split
  · rename_i hw
    rw [hw,searchCap_ten]
  · rw [searchCap,periodLimit,driftLimit_eq]

/-- No list materialization. The cutoff L bounds total period, not
the suffix length after stripping the six forced reads. -/
def bounded (W L : Nat) : Option (List Bool) :=
  scan W (min L (numericCap W) - 6) start

theorem bounded_some (h : bounded W L = some b) :
    b ∈ roots W ∧ b.length ≤ L ∧ quickMatch b = false := by
  rw [bounded,numericCap_eq] at h
  obtain ⟨⟨z,hz,hk⟩,ha,hm⟩ := scan_some h
  rw [show start.rev.reverse = front by rfl] at hz
  have hb := (accept_iff _ _).1 ha
  have h16 : 16 ≤ b.length := by have := hb.low; have := hb.nonunit; omega
  have hlen : b.length = 6+z.length := by rw [hz,List.length_append]; rfl
  exact ⟨mem_roots.mpr ⟨⟨z,hz⟩,by omega,hb⟩,by omega,hm⟩

theorem bounded_projects (h : bounded W L = none)
    (hb : b ∈ roots W) (hl : b.length ≤ L) : matchesStandard b = true := by
  rw [bounded,numericCap_eq] at h
  obtain ⟨_,hcap,hr⟩ := mem_roots.mp hb
  obtain ⟨m,s,hs⟩ := seed_of_root hr
  let w := fun i => cyclicBits b (m+i)
  let c := prefixBits b.length w
  have h6 : 6 ≤ b.length := by have := hr.low; have := hr.nonunit; omega
  have hq : quickMatch c = true :=
    scan_complete hs hs.start_valid h6 (by omega) h
  have hc : c.length = b.length := prefix_length _ _
  have he : cyclicBits c = w := prefix_cyclic hs.root.least.1 hs.root.least.2.1
  have hp : LeastReadPeriod c.length (cyclicBits c) := by
    rw [hc,he]; exact hs.root.least
  rw [quickMatch_eq hp] at hq
  obtain ⟨a,_,ha⟩ := (matchesStandard_iff c).1 hq
  apply (matchesStandard_iff b).2
  refine ⟨(m+a)%b.length,Nat.mod_lt _ hr.least.1,fun n hn => ?_⟩
  have hh := ha n (by rw [hc]; exact hn)
  rw [he] at hh
  dsimp only [w] at hh
  rw [← Nat.add_assoc] at hh
  simpa only [cyclicBits,Nat.add_mod,Nat.mod_mod] using hh

theorem bounded_iff (W L : Nat) :
    bounded W L = none ↔ ∀ b ∈ roots W, b.length ≤ L → matchesStandard b = true := by
  constructor
  · exact fun h _ hb hl => bounded_projects h hb hl
  · intro h
    cases he : bounded W L with
    | none => rfl
    | some b =>
      obtain ⟨hb,hl,hm⟩ := bounded_some he
      rw [quickMatch_eq (mem_roots.mp hb).2.2.least,h b hb hl] at hm
      contradiction

theorem bounded_counterexample (h : bounded W L = some b) :
    let s := wordRealization b.length (cyclicBits b)
    FiniteSupport s.board ∧ CapturedAtWidth W s ∧
      (∀ i, readColor s i = cyclicBits b i) ∧ ¬ EventuallyStandard s := by
  obtain ⟨hb,_,hm⟩ := bounded_some h
  exact rejected_realizes hb hm

theorem full_iff (W : Nat) :
    bounded W (numericCap W) = none ↔
      ∀ s : State, FiniteSupport s.board → CapturedAtWidth W s → EventuallyStandard s := by
  rw [numericCap_eq,bounded_iff,← classify_iff,classify,List.all_eq_true]
  exact ⟨fun h b hb => h b hb (mem_roots.mp hb).2.1,fun h b hb _ => h b hb⟩

def ReadCap (W L : Nat) : Prop :=
  ∀ s : State, FiniteSupport s.board → CapturedAtWidth W s →
    ∃ t q : Nat, 0 < q ∧ q ≤ L ∧ ∀ n, readColor s (t+n+q) = readColor s (t+n)

/-- Any later improvement to the period cap can be used without
changing the prefix enumerator or re-proving its correctness. -/
theorem bounded_iff_of_cap (h : ReadCap W L) :
    bounded W L = none ↔
      ∀ s : State, FiniteSupport s.board → CapturedAtWidth W s → EventuallyStandard s := by
  rw [bounded_iff,← classify_iff,classify,List.all_eq_true]
  refine ⟨?_,fun h b hb _ => h b hb⟩
  intro hall b hb
  apply hall b hb
  obtain ⟨hs,hr⟩ := geometric_candidate_realizes (mem_geometric_of_root hb)
  obtain ⟨t,q,hq,hl,he⟩ := h _ (wordRealization_finite _ _) hs
  have hp := (mem_roots.mp hb).2.2.least
  refine Nat.le_trans (RootTail.eventual_period_bounds_least (N := t) hp hq ?_) hl
  intro n hn
  have hh := he (n-t)
  rw [show t+(n-t)=n by omega,hr,hr] at hh
  exact hh

#print axioms bounded_iff
#print axioms bounded_counterexample
#print axioms full_iff
#print axioms bounded_iff_of_cap
end LangtonsAnt.DiagonalStrip.Fresh.Search

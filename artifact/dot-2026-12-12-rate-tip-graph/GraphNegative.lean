import GraphDescent

/-!
# Executable rank verification and the exact finite obstruction threshold
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

variable {m n : Nat} {r : Letter → Nat} {v : View} {t : Nat}

/-- Check the range at every bounded vertex; only defined arcs are
subject to the strict descent check. -/
def bad (m n : Nat) (r : Letter → Nat) (a : Letter) :=
  decide (n≤r a) || match arc m a with
    | none => false
    | some b => decide (r a≤r b)

def audit (m n : Nat) (r : Letter → Nat) := !(anyLetter m (bad m n r))

theorem audit_iff (hm : 0<m) :
    audit m n r=true ↔ (∀ a, Bounded m a → r a<n) ∧ Drops m r := by
  rw [audit,Bool.not_eq_true']
  constructor
  · intro h
    have hn (a : Letter) (ha : Bounded m a) : ¬(bad m n r a=true) := by
      intro he
      have := anyLetter_iff.mpr ⟨a,ha,he⟩
      rw [h] at this;contradiction
    constructor
    · intro a ha
      have := hn a ha
      simp only [bad,Bool.or_eq_true,decide_eq_true_eq] at this
      omega
    intro a b he
    have := hn a (endpoints hm he).1
    simp only [bad,he,Bool.or_eq_true,decide_eq_true_eq] at this
    omega
  rintro ⟨hb,hr⟩
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨a,ha,h⟩ := anyLetter_iff.mp he
  have := hb a ha
  cases hc : arc m a with
  | none => simp only [bad,hc,Bool.or_false,decide_eq_true_eq] at h;omega
  | some b =>
    have := hr _ _ hc
    simp only [bad,hc,Bool.or_eq_true,decide_eq_true_eq] at h
    omega

theorem audited_barrier (hm : 0<m) (hn : 0<n) (h : audit m n r=true) :
    Barrier m (2*n+1) := by
  obtain ⟨hb,hr⟩ := (audit_iff hm).mp h
  apply (barrier_iff hm hn).mpr
  intro a
  cases he : walk m n a with
  | none => rfl
  | some b =>
    obtain ⟨ha,p,_⟩ := path hm hn he
    have hu := hb a (ha ▸ (code_address (first p (by omega)) hm).1)
    have hd := hr.price he
    omega

theorem finite_negative (hm : 0<m) (hn : 0<n) :
    Barrier m (2*n+1) ↔ ∃ r, audit m n r=true := by
  constructor
  · intro h
    obtain ⟨r,hr,ha⟩ := (rank_iff hm hn).mp h
    exact ⟨r,(audit_iff hm).mpr ⟨fun a _ => hr a,ha⟩⟩
  exact fun ⟨_,h⟩ => audited_barrier hm hn h

theorem global_negative (hm : 0<m) :
    ¬Occurs m ↔ ∃ r, audit m (slots m) r=true := by
  constructor
  · intro h
    obtain ⟨r,hr,ha⟩ := (bounded_dual hm).mp h
    exact ⟨r,(audit_iff hm).mpr ⟨fun a _ => hr a,ha⟩⟩
  exact fun ⟨_,h⟩ => ((audit_iff hm).mp h).2.no_loop hm

theorem excludes_gaps (hm : 0<m) (hn : 0<n) (h : audit m n r=true) (hl : v.Legit) :
    ¬v.Gaps t (delay m) (2*delay m+(2*n+2)) :=
  (audited_barrier hm hn h).exclusion hl

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.audit_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.audited_barrier
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.finite_negative
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.global_negative
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.excludes_gaps

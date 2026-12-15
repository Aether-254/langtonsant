import RibbonRival6

/-!
# Any isolating set of queries needs at least 112 positions

The experimenter is even allowed queries outside the 464 positions.
For the lower bound it suffices to work on the acceptance path for
one concrete finite target.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

abbrev lane (xs : List Nat) (p : Nat) := xs.filter (fun i => i%2==p)

variable {xs U : List Nat} {l r p i : Nat}

theorem Hop.lane (h : Hop (member xs) l r) (he : l%2=p) :
    Hop (member (Probe.lane xs p)) l r := by
  refine ⟨h.lt,h.span,h.parity,List.mem_filter.mpr ⟨h.left,beq_iff_eq.mpr he⟩,
    List.mem_filter.mpr ⟨h.right,beq_iff_eq.mpr (h.parity.symm.trans he)⟩,?_⟩
  exact fun i hl hr hp hi => h.clear i hl hr hp (List.mem_filter.mp hi).1

theorem both (he : valid (lane xs 0)=true) (ho : valid (lane xs 1)=true) :
    Grammar (member xs) := by
  have good (p : Nat) (hp : p<2) : Grammar (member (lane xs p)) := by
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
    · exact valid_sound he
    exact valid_sound ho
  constructor
  · intro l r h
    exact (good (l%2) (by omega)).shape (h.lane rfl)
  · intro l j r h h'
    exact (good (l%2) (by omega)).next (h.lane rfl) (h'.lane h.parity.symm)
  · intro l i j r h h' h''
    exact (good (l%2) (by omega)).triple (h.lane rfl) (h'.lane h.parity.symm)
      (h''.lane (h.parity.trans h'.parity).symm)

def Isolates (U : List Nat) : Prop :=
  ∀ f, Grammar f → (∀ i∈U, f i ↔ i∈target) → ∀ i<464, f i ↔ beat i

theorem target_hit (hi : i<464) : i∈target ↔ beat i := by
  simp only [target_eq,List.mem_filter,List.mem_range,pulse,decide_eq_true_eq,hi,true_and,beat]

theorem upper : Isolates probes := by
  intro f g h
  apply Match.decode _ g
  intro i hi ha
  exact (h i (List.mem_filter.mpr ⟨List.mem_range.mpr hi,ha⟩)).trans (target_hit hi)

theorem toggled : i∈toggle xs ↔ (i∈target ∧ i∉xs) ∨ (i∈xs ∧ i∉target) := by
  simp [toggle]

theorem Isolates.hits (h : Isolates U) (hm : xs∈masks) : ∃ i∈xs, i∈U := by
  have hv := List.all_eq_true.mp rivals xs hm
  rw [ok,Bool.and_eq_true,Bool.and_eq_true,List.any_eq_true] at hv
  obtain ⟨⟨⟨i,hi,hl⟩,he⟩,ho⟩ := hv
  have ht := of_decide_eq_true hl
  apply Classical.byContradiction
  intro hn
  have hh : ∀ j∈U, member (toggle xs) j ↔ j∈target := by
    intro j hj
    have hnot : j∉xs := fun h' => hn ⟨j,h',hj⟩
    simp [member,toggled,hnot]
  have hs := (h _ (both he ho) hh i ht).trans (target_hit ht).symm
  by_cases hp : i∈target <;> simp [member,toggled,hi,hp] at hs

theorem cost {ms : List (List Nat)} (hd : ms.flatten.Nodup)
    (h : ∀ m∈ms, ∃ i∈m, i∈U) : ms.length≤U.length := by
  induction ms generalizing U with
  | nil => simp
  | cons m ms ih =>
    rw [List.flatten_cons,List.nodup_append] at hd
    obtain ⟨i,hi,hu⟩ := h m (by simp)
    have hr := List.length_erase_of_mem hu
    have hp := List.length_pos_of_mem hu
    have hn : ms.length≤(U.erase i).length := by
      apply ih hd.2.1
      intro n hn
      obtain ⟨j,hj,hv⟩ := h n (List.mem_cons_of_mem _ hn)
      have he := hd.2.2 i hi j (List.mem_flatten.mpr ⟨n,hn,hj⟩)
      exact ⟨j,hj,(List.mem_erase_of_ne he.symm).mpr hv⟩
    rw [List.length_cons]
    omega

theorem lower (h : Isolates U) : 112≤U.length := matched ▸ cost apart (fun _ hm => h.hits hm)

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.both
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.upper
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Isolates.hits
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.cost
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.lower

import ShapeTrace

/-! Sound and complete bounded search, including realizability of every
accepted word. The enumeration is finite, not claimed to be practical. -/

namespace LangtonsAnt.Oblique.Test
open DiagonalStrip

variable {s : State} {g : Shape} {N : Nat} {bits : List Bool}

def accepted (g : Shape) (bits : List Bool) : Bool :=
  decide (0 < bits.length) && checkConsistentWord bits.length (cyclicBits bits) &&
    ([.north,.east,.south,.west] : List Direction).any (fun d => geometry g d bits)

def candidates (g : Shape) (N : Nat) := (binaryWords N).filter (accepted g)

def inhabited (g : Shape) (N : Nat) := !(candidates g N).isEmpty

theorem accepted_iff :
    accepted g bits = true ↔
    0 < bits.length ∧ ConsistentWord bits.length (cyclicBits bits) ∧
      ∃ d, geometry g d bits = true := by
  simp only [accepted, Bool.and_eq_true, decide_eq_true_eq, checkConsistentWord_iff,
    List.any_eq_true]
  constructor
  · rintro ⟨⟨hp,hc⟩,d,_,hg⟩
    exact ⟨hp,hc,d,hg⟩
  · rintro ⟨hp,hc,d,hg⟩
    exact ⟨⟨hp,hc⟩,d,by cases d <;> simp,hg⟩

theorem realize (h : bits ∈ candidates g N) :
    ∃ s : State, ∃ v : Point, FiniteSupport s.board ∧ HighwayFrom s 0 bits.length v ∧
      g.allowed v = true ∧ Fits g s ∧ ∀ n, readColor s n = cyclicBits bits n := by
  obtain ⟨hp,hc,d,hg⟩ := accepted_iff.mp (List.mem_filter.mp h).2
  obtain ⟨s,v,hf,rfl,hh,hr⟩ := oriented_realization hp hc d
  obtain ⟨hv,hs⟩ := (geometry_spec hr hh hp).mp hg
  exact ⟨s,v,hf,hh,hv,hs,hr⟩

theorem extract_at {t P : Nat} {v : Point} (hf : FiniteSupport s.board)
    (hs : Fits g s) (hp : 0 < P) (hb : P ≤ N) (hh : HighwayFrom s t P v)
    (hv : g.allowed v = true) :
    ∃ bits ∈ candidates g N, bits.length = P ∧
      ∀ n, readColor s (t+n) = cyclicBits bits n := by
  let a := run s t
  have ht : HighwayFrom a 0 P v := by
    intro i _
    simpa only [a,← run_add,Nat.add_assoc] using hh (t+i) (by omega)
  let b := (List.range P).map (fun i => readColor a i)
  have hl : b.length = P := by simp [b]
  have hr (n : Nat) : readColor a n = cyclicBits b n := by
    unfold cyclicBits
    rw [hl]
    change _ = (((List.range P).map (fun i => readColor a i))[n%P]?).getD false
    rw [List.getElem?_map,List.getElem?_range (Nat.mod_lt n hp)]
    change _ = readColor a (n%P)
    simpa only [Nat.div_add_mod] using (ht.word_blocks (n/P) (n%P)).2
  have he (n : Nat) : readColor s (t+n) = cyclicBits b n := by
    simpa only [a,readColor,run_add] using hr n
  have hw : ConsistentWord b.length (cyclicBits b) := by
    rw [hl,← show (fun i => readColor s (t+i)) = cyclicBits b from funext he]
    exact periodic_tail_consistent_at_start hf hp hh
  have hh' : HighwayFrom a 0 b.length v := by rw [hl]; exact ht
  have hp' : 0 < b.length := by omega
  have hg := (geometry_spec (g := g) hr hh' hp').mpr ⟨hv, hs.suffix t⟩
  exact ⟨b,List.mem_filter.mpr ⟨mem_binaryWords_of_length (by omega),
    accepted_iff.mpr ⟨hp',hw,a.dir,hg⟩⟩,hl,he⟩

theorem extract (hc : canPump g N) (hf : FiniteSupport s.board) (hs : Fits g s) :
    ∃ t, ∃ bits ∈ candidates g N, ∀ n, readColor s (t+n) = cyclicBits bits n := by
  obtain ⟨t,P,v,hp,hb,hh,hv⟩ := hc s hf hs
  obtain ⟨b,hb,_,hr⟩ := extract_at hf hs hp hb hh hv
  exact ⟨t,b,hb,hr⟩

theorem inhabited_iff (hc : canPump g N) :
    inhabited g N = true ↔ ∃ s : State, FiniteSupport s.board ∧ Fits g s := by
  rw [inhabited, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · intro hn
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨s,_,hf,_,_,hs,_⟩ := realize hb
    exact ⟨s,hf,hs⟩
  · rintro ⟨s,hf,hs⟩ h
    obtain ⟨_,b,hb,_⟩ := extract hc hf hs
    rw [h] at hb
    contradiction

end LangtonsAnt.Oblique.Test

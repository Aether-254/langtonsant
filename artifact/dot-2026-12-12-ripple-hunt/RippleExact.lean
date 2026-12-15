import RippleFinish
import RipplePath

/-!
# Exact decision problem for arbitrary finite support budgets

The search accepts exactly when an n+2-bit prefix can be observed
with both keys. The search may witness two different support caps.
The equal-cap case decides whether every observation at that length
certifies its key.
-/
namespace LangtonsAnt.Ripple.Hunt

variable {m n A B : Nat}

theorem seek_iff :
    seek A B n=true ↔ ∃ x : Nat → Bool, ∃ k : Bool,
      Realizes x k n A ∧ Realizes x (!k) n B := by
  constructor
  · intro h
    obtain ⟨C,hc,hb⟩ := prices h
    let a := gate (LangtonsAnt.flip C heel)
    let z : State := ⟨C,(0,0),.north⟩
    have he : step a=z := by
      have hf : LangtonsAnt.flip (LangtonsAnt.flip C heel) heel=C := by
        funext p
        by_cases e : p=heel <;> simp [LangtonsAnt.flip,e]
      rw [show a=gate _ from rfl,gate_step,hf]
    have hw : guess (signal a) (key a)=readColor z := by
      rw [right_guess,he]
      funext i
      exact normalize_readColor _ _ _ _
    have hp : check (signal a) (key a) n=true := present a (fun _ _ => rfl) rfl
    refine ⟨signal a,key a,minimal.mpr ⟨hp,?_⟩,minimal.mpr ⟨both_keys hp,?_⟩⟩
    · rw [hw]; exact hc
    · apply hb
      rw [←hw]
      exact opposite_guess _ _
  · rintro ⟨_,_,ha,hb⟩
    exact possible_path ha hb

theorem seek_boards :
    seek A B n=true ↔ ∃ a b : State, Light a A ∧ Light b B ∧
      Same (signal a) (signal b) (n+2) ∧ key a ≠ key b := by
  rw [seek_iff]
  constructor
  · rintro ⟨_,k,⟨a,ha,hk,he⟩,b,hb,hl,hf⟩
    exact ⟨a,b,ha,hb,fun i hi => (he i hi).trans (hf i hi).symm,by rw [hk,hl];simp⟩
  · rintro ⟨a,b,ha,hb,hp,hk⟩
    exact ⟨signal b,key a,⟨a,ha,rfl,hp⟩,b,hb,
      by revert hk; cases key a <;> cases key b <;> decide,fun _ _ => rfl⟩

theorem enough_iff : Enough m (n+2) ↔ seek m m n=false := by
  constructor
  · intro h
    cases he : seek m m n with
    | false => rfl
    | true =>
      obtain ⟨a,b,ha,hb,hp,hk⟩ := seek_boards.mp he
      exact False.elim (hk ((optimal hb _).mp (h b hb) a ha hp))
  · exact fun h _ ha => cutoff h ha

theorem seek_shorter (h : seek A B n=true) {j : Nat} (hj : j≤n) : seek A B j=true := by
  obtain ⟨a,b,ha,hb,hp,hk⟩ := seek_boards.mp h
  exact seek_boards.mpr ⟨a,b,ha,hb,hp.limit (by omega),hk⟩

theorem seek_symm : seek A B n=true ↔ seek B A n=true := by
  rw [seek_boards,seek_boards]
  constructor <;> rintro ⟨a,b,ha,hb,hp,hk⟩ <;>
    exact ⟨b,a,hb,ha,fun i hi => (hp i hi).symm,Ne.symm hk⟩

end LangtonsAnt.Ripple.Hunt

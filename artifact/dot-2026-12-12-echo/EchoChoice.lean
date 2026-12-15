import EchoTrial
import LedgerChoice

/-!
# Search a finite family of periods

For each candidate period p only T+p−n missing bits are searched,
using truncated subtraction. Once n≥T+B, the bounded-family test
performs no search over unknown bits.
-/
namespace LangtonsAnt.Pigment.Echo
open Ledger Fuse
set_option maxHeartbeats 0
variable {P T B C n : Nat} {xs : List Bool} {f : FiniteState} {Q : State → Prop}

def seek (test : FiniteState → Bool) (T P C : Nat) (xs : List Bool) :=
  search (trial test T P C) (T+P-xs.length) xs

def anyClock (test : Nat → FiniteState → Bool) (T B C : Nat) (xs : List Bool) :=
  (List.range B).any fun k => seek (test (k+1)) T (k+1) C xs

theorem seek_iff {test : FiniteState → Bool} (p : 0<P)
    (ok : ∀ g, test g=true ↔ Clock T P g.toState) :
    seek test T P C xs=true ↔ Possible (Clock T P) C xs := by
  rw [seek,search_iff,←extension (Clock T P) C xs (T+P-xs.length)]
  constructor
  · rintro ⟨ys,e,h⟩
    exact ⟨ys,e,(trial_iff p ok (by rw [List.length_append];omega)).mp h⟩
  rintro ⟨ys,e,h⟩
  exact ⟨ys,e,(trial_iff p ok (by rw [List.length_append];omega)).mpr h⟩

theorem anyClock_iff {test : Nat → FiniteState → Bool}
    (ok : ∀ k, 0<k → ∀ g, test k g=true ↔ Clock T k g.toState) :
    anyClock test T B C xs=true ↔ Possible (By T B) C xs := by
  simp only [anyClock,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨k,l,h⟩
    obtain ⟨g,d,u,e,c⟩ := (seek_iff (Nat.succ_pos k) (ok _ (by omega))).mp h
    exact ⟨g,d,u,e,k+1,by omega,by omega,c⟩
  rintro ⟨g,d,u,e,_|k,l,b,c⟩
  · omega
  exact ⟨k,by omega,(seek_iff (Nat.succ_pos k) (ok _ (by omega))).mpr ⟨g,d,u,e,c⟩⟩

theorem on_tape : Possible Q C (tape f.toState n) ↔
    ∃ g : FiniteState, g.black.Nodup ∧ g.black.length≤C ∧ Same g.toState f.toState n ∧ Q g.toState := by
  have e : (tape f.toState n).length=n := by simp [tape]
  simp only [Possible,e,tape_eq]

theorem smaller (h : Possible Q C (tape f.toState n)) {m : Nat} (l : m≤n) :
    Possible Q C (tape f.toState m) := by
  obtain ⟨g,d,u,w,q⟩ := on_tape.mp h
  exact on_tape.mpr ⟨g,d,u,shorten w l,q⟩

theorem no_later (pin : Pinned Q) (inv : Invariant Q) (neg : ¬Q f.toState) (C : Nat) :
    ∃ N, ∀ n≥N, ¬Possible Q C (tape f.toState n) := by
  obtain ⟨N,u⟩ := pin.reject inv neg
  refine ⟨N,?_⟩
  intro n l h
  obtain ⟨g,_,_,w,q⟩ := on_tape.mp h
  exact u _ (shorten w l) q

#print axioms seek_iff
#print axioms anyClock_iff
#print axioms smaller
#print axioms no_later
end LangtonsAnt.Pigment.Echo

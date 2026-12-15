import RippleHunt

namespace LangtonsAnt.Ripple.Hunt

variable {a : State} {u : Nat → Bool} {L : Memory} {i n A B : Nat}

theorem drive (hp : a.pos=(0,0)) (hd : a.dir=.north)
    (hc : ∀ j, u j≠readColor a j) (h : Matches a i L)
    (ha : bill (readColor a) (i+n) ≤ bill (readColor a) i+A)
    (hb : bill u (i+n) ≤ bill u i+B) :
    hunt n (run a i).pos (run a i).dir L A B=true := by
  induction n generalizing i A B L with
  | zero => rfl
  | succ n ih =>
    have h' := advance hp hd h
    have h₁ := bill_mono (readColor a) (show i+1≤i+(n+1) by omega)
    have h₂ := bill_mono u (show i+1≤i+(n+1) by omega)
    have e : i+1+n=i+(n+1) := by omega
    have go (A' B' : Nat) (ha' : bill (readColor a) (i+(n+1)) ≤ bill (readColor a) (i+1)+A')
        (hb' : bill u (i+(n+1)) ≤ bill u (i+1)+B') :
        hunt n (move (run a i).pos (turn (readColor a i) (run a i).dir))
          (turn (readColor a i) (run a i).dir)
          (((run a i).pos,!readColor a i)::L) A' B'=true :=
      ih h' (by rw [e]; exact ha') (by rw [e];exact hb')
    by_cases he : (run a i).pos∈roll (readColor a) i
    · obtain ⟨ht,hq⟩ := known hp hd hc he
      simp only [hunt,h _,he,↓reduceIte]
      exact go A B (by omega) (by omega)
    · obtain ⟨ht,hq⟩ := fresh hp hd hc he
      simp only [hunt,h _,he,↓reduceIte,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      have hj := price_twice (run a i).pos (readColor a i)
      cases hx : price (run a i).pos (readColor a i) <;>
        simp only [hx,↓reduceIte,Bool.false_eq_true] at ht hq hj
      · right
        refine ⟨by omega,?_⟩
        rw [hj]
        exact go A (B-1) (by omega) (by omega)
      · left
        refine ⟨by omega,?_⟩
        rw [hj]
        exact go (A-1) B (by omega) (by omega)

theorem has_path (hp : a.pos=(0,0)) (hd : a.dir=.north)
    (hc : ∀ j, u j≠readColor a j)
    (ha : bill (readColor a) n ≤ A) (hb : bill u n ≤ B) : seek A B n=true := by
  have h : Matches a 0 [] := by simp [Matches,peek,roll]
  have hh := drive (n:=n) (A:=A) (B:=B) hp hd hc h
    (by simpa [bill,invoice] using ha) (by simpa [bill,invoice] using hb)
  simpa only [seek,run_zero,hp,hd] using hh

theorem possible_path {x : Nat → Bool} {k : Bool} (ha : Realizes x k n A)
    (hb : Realizes x (!k) n B) : seek A B n=true := by
  obtain ⟨a,h₁,rfl,he⟩ := ha
  have h₂ := (minimal.mp hb).2
  rw [←(he.guess_eq _).bill_eq] at h₂
  have h₃ := bill_le h₁ n
  have hc := opposite_guess (signal a) (key a)
  rw [right_guess] at h₃ hc
  exact has_path (canonical_pos _) (canonical_dir _) hc h₃ h₂

theorem cutoff (hu : seek A A n=false) (ha : Light a A) :
    stop (signal a) (n+2) A=some (key a) := by
  rw [stop_iff]
  have hs := possible_self ha (n+2)
  refine ⟨hs,fun hn => ?_⟩
  have he := possible_path (n:=n) hs hn
  simp [hu] at he

end LangtonsAnt.Ripple.Hunt

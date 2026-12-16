import SnowSquare

/-!
# Reusing the discovery checker at the all-fresh equality edge

The opening deficit here is 20, not the original 23. Everything
else, including the checked legal rows and the reject procedure,
is unchanged. The physical hypothesis V=N rules out every return cue.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Glaze.Clear
open Survey Glaze.One

variable {s : State} {t N m : Nat} {x : Row} {vs : List Point}

theorem size (s : State) (n : Nat) : reach s n≤n := by
  have h := (gap s 0 n).2
  simpa only [Nat.zero_add,show reach s 0=0 from rfl] using h

theorem fresh_at (hv : reach s N=N) (ht : t<N) : Survey.fresh s t=true := by
  have hg := (gap s (t+1) (N-(t+1))).2
  rw [Nat.add_sub_of_le ht] at hg
  have := size s t
  cases he : Survey.fresh s t with
  | true => rfl
  | false =>
    have h : reach s (t+1)=reach s t := by
      unfold reach;rw [advance,he];rfl
    omega

private theorem every {tab : List Row} (hc : check rate tab=true) (hx : x∈tab) :
    legal rate tab x=true := by
  cases tab with
  | nil => contradiction
  | cons y ys =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at hc
    exact hc.2 x hx

theorem step (hv : reach s N=N) (he : 7*N+20≤score s N)
    (hx : x∈table) (hw : Tail s t x.past) (hc : score s t+x.credit≤7*t+20)
    (ht : t<N) :
    x.cue=[] ∧ ∃ y, exitRow x (readColor s t)=some y ∧
      toll x (readColor s t)+y.credit=7+x.credit ∧ y∈table ∧
      Tail s (t+1) y.past ∧ score s (t+1)+y.credit≤7*(t+1)+20 := by
  have hf := fresh_at hv ht
  have hl := every checked hx
  unfold legal at hl
  split at hl
  next hz =>
    rw [Bool.and_eq_true] at hl
    have hb : edge rate table x (readColor s t) (toll x (readColor s t))=true := by
      rw [toll,ite_eq_left hz]
      cases readColor s t
      · exact hl.1
      · exact hl.2
    have hs : score s (t+1)=score s t+toll x (readColor s t) := by
      simpa [score,toll,hz,rate,fee,hf] using earn rate s t
    unfold edge at hb
    split at hb
    · contradiction
    next y hy =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at hb
      have hm : y∈table := List.mem_of_getElem? hy
      have hp : Tail s (t+1) y.past := hw.extend.keep hb.1
      have hg := remaining hm hp (N-(t+1))
      rw [Nat.add_sub_of_le ht] at hg
      have hb' : toll x (readColor s t)+y.credit≤7+x.credit := hb.2
      exact ⟨hz,y,hy,by omega,hm,hp,by omega⟩
  next hz =>
    rw [Bool.and_eq_true,Bool.and_eq_true] at hl
    have := (hw.keep hl.1.1).forced hl.1.2
    rw [hf] at this
    exact (Bool.noConfusion this.1)

private theorem grow (h : History s t vs) :
    History s (t+1) (wordPos (readColor s) t::vs) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact ⟨t,by omega,rfl⟩
  obtain ⟨i,hi,he⟩ := h z hz
  exact ⟨i,by omega,he⟩

theorem tight (hv : reach s N=N) (he : 7*N+20≤score s N)
    (hx : x∈table) (hw : Tail s t x.past) (hc : score s t+x.credit≤7*t+20)
    (hh : History s t vs) (ht : t+m≤N) :
    reject m x 0 (wordTrace (readColor s) t) vs=false := by
  induction m generalizing t x vs with
  | zero => rfl
  | succ m ih =>
    have hl : t<N := by omega
    obtain ⟨hz,y,hy,hy',hm,hp,hs⟩ := step hv he hx hw hc hl
    have hd : wordPos (readColor s) t∉vs := by
      intro hz'
      obtain ⟨i,hi,ha⟩ := hh _ hz'
      exact fresh_iff.mp (fresh_at hv hl) i hi ((frame_eq s i t).mp ha)
    have child : link (reject m) x 0 (wordTrace (readColor s) t) vs (readColor s t)=false := by
      unfold link
      rw [hy]
      simp only [ite_eq_left hy']
      exact ih hm hp hs (grow hh) (by omega)
    unfold wordPos at hd
    simp only [reject]
    rw [ite_eq_left hz,decide_eq_false hd]
    cases hb : readColor s t <;> rw [hb] at child <;> simp [child]

#print axioms fresh_at
#print axioms step
#print axioms tight
end LangtonsAnt.Oblique.Clock.Snow.Glaze.Clear

import RateTax

/-!
# Paying for a missing fork

Use a tallest column in the missing half. Its excess fixes the length
of a rich erased interval, and bounds the height of every column in
that interval, so the total dyadic charge covers one capped term.
-/

namespace LangtonsAnt.RangePower.Surge.Rate
open Profile (top top_ge top_member line)
noncomputable section

variable {u v : Int → Nat} {k M t j a n : Nat} {x l r : Int}

theorem rich (run : RunRight u v k) (hm : ∀ z, u z≤M) (hj : j≤k) (hx : x<r)
    (hr : u r<t) (hn : ∀ z, x≤z → z<r → v z<t) (hh : t+slack k+1 ≤ u x) :
    ∃ e≤M, ∃ p : Int, x≤p ∧ p+↑(span j*2^e)≤r ∧
      ∀ w, p≤w → w<p+↑(span j*2^e) →
        t+slack k≤u w ∧ u w≤t+slack k+1+e ∧ v w<t := by
  let P := fun i => ∃ z, x≤z ∧ z<r ∧ u z=i
  have hh' := top_ge (P:=P) (hm x) ⟨x,Int.le_refl _,hx,rfl⟩
  obtain ⟨p,hp,he,hu⟩ := top_member (show 0<top P M by omega)
  let e := u p - (t+slack k+1)
  have hf : u p=t+slack k+1+e := by unfold e;omega
  have h := run j hj t e p r he hr (fun z hz => hn z (Int.le_trans hp hz)) hf
  have hw := Nat.mul_pos (span_pos j) (Nat.pow_pos (by decide : 0<2) (n:=e))
  have hw' := (h (span j*2^e-1) (by omega)).1
  refine ⟨e,by have := hm p;omega,p,hp,by omega,?_⟩
  intro w hl hb
  have hq := h (w-p).toNat (by omega)
  rw [show p+↑(w-p).toNat=w by omega] at hq
  have ht := top_ge (P:=P) (hm w) ⟨w,by omega,hq.1,rfl⟩
  exact ⟨hq.2,by omega,hn w (by omega) hq.1⟩

theorem split_pay (right : RunRight u v k)
    (left : RunRight (fun z => u (-z)) (fun z => v (-z)) k)
    (hm : ∀ z, u z≤M) (hj : j≤k) (hl : u (l-1)<a) (hr : u (l+n)<a)
    (hx : l≤x) (he : x<l+n) (hh : a+radius j+slack k+1≤u x) :
    Fork v l n a (radius j) x ∨ 2^M*span j ≤ line l n (tax u v M (slack k) j a) := by
  by_cases hq : ∃ q, x≤q ∧ q<l+n ∧ a+radius j ≤ v q
  · obtain ⟨q,hi,hQ,hv⟩ := hq
    by_cases hp : ∃ p, l≤p ∧ p≤x ∧ a+radius j ≤ v p
    · obtain ⟨p,hp,hP,hu⟩ := hp
      exact Or.inl ⟨p,q,hp,hP,hi,hQ,hu,hv⟩
    have hn : ∀ z, -x≤z → z<1-l → v (-z)<a+radius j := by
      intro z hz hz'
      exact Nat.lt_of_not_ge (fun h => hp ⟨-z,by omega,by omega,h⟩)
    obtain ⟨e,he',p,hp',hb,hw⟩ := rich left (fun z => hm (-z)) hj
      (show -x < 1-l by omega) (by rw [show -(1-l)=l-1 by omega];omega) hn
      (by rwa [Int.neg_neg])
    right
    apply pay (p:=1-p-↑(span j*2^e)) he' (by omega) (by omega)
    intro w hw₁ hw₂
    have ht := hw (-w) (by omega) (by omega)
    rwa [Int.neg_neg] at ht
  · have hn : ∀ z, x≤z → z<l+n → v z<a+radius j := by
      intro z hz hz'
      exact Nat.lt_of_not_ge (fun h => hq ⟨z,hz,hz',h⟩)
    obtain ⟨e,he',p,hp',hb,hw⟩ := rich right hm hj he (by omega) hn hh
    exact Or.inr (pay he' (Int.le_trans hx hp') hb hw)

end
end LangtonsAnt.RangePower.Surge.Rate

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace Erdos1191Stage77Columns

private def fast (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | fuel+1, e =>
    if e=0 then 1 % n else
    let x := fast n a fuel (e/2)
    if e%2=0 then (x*x)%n else (x*x*a)%n

private lemma fast_lt (n a fuel e : ℕ) (pos : 0<n) : fast n a fuel e<n := by
  cases fuel with
  | zero => exact Nat.mod_lt _ pos
  | succ k =>
    simp only [fast]
    split
    · exact Nat.mod_lt _ pos
    · split <;> exact Nat.mod_lt _ pos

private lemma fast_correct (n a fuel e : ℕ) (bound : e<2^fuel) :
    (fast n a fuel e : ZMod n)=(a:ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
    have he : e=0 := by simpa using bound
    subst e
    simp [fast,ZMod.natCast_mod]
  | succ k ih =>
    rw [pow_succ] at bound
    have small : e/2<2^k := by omega
    by_cases zero : e=0
    · subst e
      simp [fast,ZMod.natCast_mod]
    · simp only [fast,if_neg zero]
      split
      next h =>
        rw [ZMod.natCast_mod,Nat.cast_mul,ih _ small,← pow_add]
        congr 1
        omega
      next h =>
        rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih _ small,← pow_add,← pow_succ]
        congr 1
        omega

private lemma mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (pr : ∀ x ∈ L, x.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact List.mem_cons.mpr (Or.inl (((Nat.dvd_prime (pr x (by simp))).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun v hv => pr v (List.mem_cons_of_mem _ hv)) h))


private lemma append_prime {p : ℕ} {L : List ℕ} (hp : p.Prime)
    (hL : ∀ q ∈ L, q.Prime) : ∀ q ∈ p::L, q.Prime := List.forall_mem_cons.mpr ⟨hp,hL⟩

private lemma no_primes : ∀ q ∈ ([] : List ℕ), q.Prime := by simp

private lemma lucas {p g : ℕ} (L : List ℕ) (hp : ∀ q ∈ L, q.Prime)
    (calc' : 1<p ∧ p<2^64 ∧ L.prod=p-1 ∧ fast p g 64 (p-1)=1 ∧
      ∀ q ∈ L, fast p g 64 ((p-1)/q)≠1) : p.Prime := by
  obtain ⟨large,lim,fac,fermat,residual⟩ := calc'
  have bound : p-1<2^64 := by omega
  apply lucas_primality p (g : ZMod p)
  · rw [← fast_correct _ _ 64 _ bound,fermat,Nat.cast_one]
  · intro q hq hd he
    have mem := mem_factors hq L hp (fac.symm ▸ hd)
    have small := (Nat.div_le_self (p-1) q).trans_lt bound
    rw [← fast_correct _ _ 64 _ small] at he
    have val : (fast p g 64 ((p-1)/q) : ZMod p)=(1:ℕ) := by simpa using he
    exact residual q mem (((ZMod.natCast_eq_natCast_iff _ _ _).mp val).eq_of_lt_of_lt
      (fast_lt _ _ _ _ (by omega)) large)

def mark (j p e : ℕ) : Prop :=
  (2^(j-1)).sqrt/4<p ∧ p≤(2^j).sqrt/4 ∧ p.Prime ∧ p%12=1 ∧ e<2^j ∧
    (5 : ZMod (2^(j+2)))^e=(p : ZMod (2^(j+2)))

private lemma make_mark {j p e : ℕ} (hp : p.Prime)
    (good : 2^(j-1)<(4*p)^2 ∧ (4*p)^2≤2^j ∧ p%12=1 ∧ e<2^j ∧
       fast (2^(j+2)) 5 j e=p) : mark j p e := by
  obtain ⟨lo,hi,cls,lim,val⟩ := good
  have a := Nat.sqrt_lt'.mpr lo
  have b := Nat.le_sqrt'.mpr hi
  exact ⟨by omega,by omega,hp,cls,lim,by
    have hz := fast_correct (2^(j+2)) 5 j e lim
    rw [val] at hz
    exact hz.symm⟩

private theorem prime_2 : Nat.Prime 2 :=
  lucas (g:=1) [] no_primes (by decide +kernel)
private theorem prime_3 : Nat.Prime 3 :=
  lucas (g:=2) [2] (append_prime prime_2 no_primes) (by decide +kernel)
private theorem prime_5 : Nat.Prime 5 :=
  lucas (g:=2) [2, 2] (append_prime prime_2 (append_prime prime_2 no_primes)) (by decide +kernel)
private theorem prime_7 : Nat.Prime 7 :=
  lucas (g:=3) [2, 3] (append_prime prime_2 (append_prime prime_3 no_primes)) (by decide +kernel)
private theorem prime_11 : Nat.Prime 11 :=
  lucas (g:=2) [2, 5] (append_prime prime_2 (append_prime prime_5 no_primes)) (by decide +kernel)
private theorem prime_13 : Nat.Prime 13 :=
  lucas (g:=2) [2, 2, 3] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 no_primes))) (by decide +kernel)
private theorem prime_17 : Nat.Prime 17 :=
  lucas (g:=3) [2, 2, 2, 2] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 no_primes)))) (by decide +kernel)
private theorem prime_19 : Nat.Prime 19 :=
  lucas (g:=2) [2, 3, 3] (append_prime prime_2 (append_prime prime_3 (append_prime prime_3 no_primes))) (by decide +kernel)
private theorem prime_23 : Nat.Prime 23 :=
  lucas (g:=5) [2, 11] (append_prime prime_2 (append_prime prime_11 no_primes)) (by decide +kernel)
private theorem prime_29 : Nat.Prime 29 :=
  lucas (g:=2) [2, 2, 7] (append_prime prime_2 (append_prime prime_2 (append_prime prime_7 no_primes))) (by decide +kernel)
private theorem prime_31 : Nat.Prime 31 :=
  lucas (g:=3) [2, 3, 5] (append_prime prime_2 (append_prime prime_3 (append_prime prime_5 no_primes))) (by decide +kernel)
private theorem prime_41 : Nat.Prime 41 :=
  lucas (g:=6) [2, 2, 2, 5] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_5 no_primes)))) (by decide +kernel)
private theorem prime_43 : Nat.Prime 43 :=
  lucas (g:=3) [2, 3, 7] (append_prime prime_2 (append_prime prime_3 (append_prime prime_7 no_primes))) (by decide +kernel)
private theorem prime_47 : Nat.Prime 47 :=
  lucas (g:=5) [2, 23] (append_prime prime_2 (append_prime prime_23 no_primes)) (by decide +kernel)
private theorem prime_59 : Nat.Prime 59 :=
  lucas (g:=2) [2, 29] (append_prime prime_2 (append_prime prime_29 no_primes)) (by decide +kernel)
private theorem prime_67 : Nat.Prime 67 :=
  lucas (g:=2) [2, 3, 11] (append_prime prime_2 (append_prime prime_3 (append_prime prime_11 no_primes))) (by decide +kernel)
private theorem prime_71 : Nat.Prime 71 :=
  lucas (g:=7) [2, 5, 7] (append_prime prime_2 (append_prime prime_5 (append_prime prime_7 no_primes))) (by decide +kernel)
private theorem prime_79 : Nat.Prime 79 :=
  lucas (g:=3) [2, 3, 13] (append_prime prime_2 (append_prime prime_3 (append_prime prime_13 no_primes))) (by decide +kernel)
private theorem prime_83 : Nat.Prime 83 :=
  lucas (g:=2) [2, 41] (append_prime prime_2 (append_prime prime_41 no_primes)) (by decide +kernel)
private theorem prime_97 : Nat.Prime 97 :=
  lucas (g:=5) [2, 2, 2, 2, 2, 3] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 no_primes)))))) (by decide +kernel)
private theorem prime_101 : Nat.Prime 101 :=
  lucas (g:=2) [2, 2, 5, 5] (append_prime prime_2 (append_prime prime_2 (append_prime prime_5 (append_prime prime_5 no_primes)))) (by decide +kernel)
private theorem prime_103 : Nat.Prime 103 :=
  lucas (g:=5) [2, 3, 17] (append_prime prime_2 (append_prime prime_3 (append_prime prime_17 no_primes))) (by decide +kernel)
private theorem prime_137 : Nat.Prime 137 :=
  lucas (g:=3) [2, 2, 2, 17] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_17 no_primes)))) (by decide +kernel)
private theorem prime_151 : Nat.Prime 151 :=
  lucas (g:=6) [2, 3, 5, 5] (append_prime prime_2 (append_prime prime_3 (append_prime prime_5 (append_prime prime_5 no_primes)))) (by decide +kernel)
private theorem prime_167 : Nat.Prime 167 :=
  lucas (g:=5) [2, 83] (append_prime prime_2 (append_prime prime_83 no_primes)) (by decide +kernel)
private theorem prime_173 : Nat.Prime 173 :=
  lucas (g:=2) [2, 2, 43] (append_prime prime_2 (append_prime prime_2 (append_prime prime_43 no_primes))) (by decide +kernel)
private theorem prime_313 : Nat.Prime 313 :=
  lucas (g:=10) [2, 2, 2, 3, 13] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_13 no_primes))))) (by decide +kernel)
private theorem prime_337 : Nat.Prime 337 :=
  lucas (g:=10) [2, 2, 2, 2, 3, 7] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_7 no_primes)))))) (by decide +kernel)
private theorem prime_347 : Nat.Prime 347 :=
  lucas (g:=2) [2, 173] (append_prime prime_2 (append_prime prime_173 no_primes)) (by decide +kernel)
private theorem prime_349 : Nat.Prime 349 :=
  lucas (g:=2) [2, 2, 3, 29] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_29 no_primes)))) (by decide +kernel)
private theorem prime_421 : Nat.Prime 421 :=
  lucas (g:=2) [2, 2, 3, 5, 7] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_5 (append_prime prime_7 no_primes))))) (by decide +kernel)
private theorem prime_431 : Nat.Prime 431 :=
  lucas (g:=7) [2, 5, 43] (append_prime prime_2 (append_prime prime_5 (append_prime prime_43 no_primes))) (by decide +kernel)
private theorem prime_443 : Nat.Prime 443 :=
  lucas (g:=2) [2, 13, 17] (append_prime prime_2 (append_prime prime_13 (append_prime prime_17 no_primes))) (by decide +kernel)
private theorem prime_457 : Nat.Prime 457 :=
  lucas (g:=13) [2, 2, 2, 3, 19] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_19 no_primes))))) (by decide +kernel)
private theorem prime_601 : Nat.Prime 601 :=
  lucas (g:=7) [2, 2, 2, 3, 5, 5] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_5 (append_prime prime_5 no_primes)))))) (by decide +kernel)
private theorem prime_619 : Nat.Prime 619 :=
  lucas (g:=2) [2, 3, 103] (append_prime prime_2 (append_prime prime_3 (append_prime prime_103 no_primes))) (by decide +kernel)
private theorem prime_661 : Nat.Prime 661 :=
  lucas (g:=2) [2, 2, 3, 5, 11] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_5 (append_prime prime_11 no_primes))))) (by decide +kernel)
private theorem prime_677 : Nat.Prime 677 :=
  lucas (g:=2) [2, 2, 13, 13] (append_prime prime_2 (append_prime prime_2 (append_prime prime_13 (append_prime prime_13 no_primes)))) (by decide +kernel)
private theorem prime_853 : Nat.Prime 853 :=
  lucas (g:=2) [2, 2, 3, 71] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_71 no_primes)))) (by decide +kernel)
private theorem prime_919 : Nat.Prime 919 :=
  lucas (g:=7) [2, 3, 3, 3, 17] (append_prime prime_2 (append_prime prime_3 (append_prime prime_3 (append_prime prime_3 (append_prime prime_17 no_primes))))) (by decide +kernel)
private theorem prime_1103 : Nat.Prime 1103 :=
  lucas (g:=5) [2, 19, 29] (append_prime prime_2 (append_prime prime_19 (append_prime prime_29 no_primes))) (by decide +kernel)
private theorem prime_1181 : Nat.Prime 1181 :=
  lucas (g:=7) [2, 2, 5, 59] (append_prime prime_2 (append_prime prime_2 (append_prime prime_5 (append_prime prime_59 no_primes)))) (by decide +kernel)
private theorem prime_1783 : Nat.Prime 1783 :=
  lucas (g:=10) [2, 3, 3, 3, 3, 11] (append_prime prime_2 (append_prime prime_3 (append_prime prime_3 (append_prime prime_3 (append_prime prime_3 (append_prime prime_11 no_primes)))))) (by decide +kernel)
private theorem prime_2083 : Nat.Prime 2083 :=
  lucas (g:=2) [2, 3, 347] (append_prime prime_2 (append_prime prime_3 (append_prime prime_347 no_primes))) (by decide +kernel)
private theorem prime_2207 : Nat.Prime 2207 :=
  lucas (g:=5) [2, 1103] (append_prime prime_2 (append_prime prime_1103 no_primes)) (by decide +kernel)
private theorem prime_3677 : Nat.Prime 3677 :=
  lucas (g:=2) [2, 2, 919] (append_prime prime_2 (append_prime prime_2 (append_prime prime_919 no_primes))) (by decide +kernel)
private theorem prime_3793 : Nat.Prime 3793 :=
  lucas (g:=5) [2, 2, 2, 2, 3, 79] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_79 no_primes)))))) (by decide +kernel)
private theorem prime_5011 : Nat.Prime 5011 :=
  lucas (g:=2) [2, 3, 5, 167] (append_prime prime_2 (append_prime prime_3 (append_prime prime_5 (append_prime prime_167 no_primes)))) (by decide +kernel)
private theorem prime_5393 : Nat.Prime 5393 :=
  lucas (g:=3) [2, 2, 2, 2, 337] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_337 no_primes))))) (by decide +kernel)
private theorem prime_8179 : Nat.Prime 8179 :=
  lucas (g:=2) [2, 3, 29, 47] (append_prime prime_2 (append_prime prime_3 (append_prime prime_29 (append_prime prime_47 no_primes)))) (by decide +kernel)
private theorem prime_15173 : Nat.Prime 15173 :=
  lucas (g:=2) [2, 2, 3793] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3793 no_primes))) (by decide +kernel)
private theorem prime_24109 : Nat.Prime 24109 :=
  lucas (g:=2) [2, 2, 3, 7, 7, 41] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_7 (append_prime prime_7 (append_prime prime_41 no_primes)))))) (by decide +kernel)
private theorem prime_30347 : Nat.Prime 30347 :=
  lucas (g:=2) [2, 15173] (append_prime prime_2 (append_prime prime_15173 no_primes)) (by decide +kernel)
private theorem prime_65287 : Nat.Prime 65287 :=
  lucas (g:=3) [2, 3, 3, 3, 3, 13, 31] (append_prime prime_2 (append_prime prime_3 (append_prime prime_3 (append_prime prime_3 (append_prime prime_3 (append_prime prime_13 (append_prime prime_31 no_primes))))))) (by decide +kernel)
private theorem prime_143609 : Nat.Prime 143609 :=
  lucas (g:=3) [2, 2, 2, 29, 619] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_29 (append_prime prime_619 no_primes))))) (by decide +kernel)
private theorem prime_173651 : Nat.Prime 173651 :=
  lucas (g:=2) [2, 5, 5, 23, 151] (append_prime prime_2 (append_prime prime_5 (append_prime prime_5 (append_prime prime_23 (append_prime prime_151 no_primes))))) (by decide +kernel)
private theorem prime_202001 : Nat.Prime 202001 :=
  lucas (g:=3) [2, 2, 2, 2, 5, 5, 5, 101] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_5 (append_prime prime_5 (append_prime prime_5 (append_prime prime_101 no_primes)))))))) (by decide +kernel)
private theorem prime_230507 : Nat.Prime 230507 :=
  lucas (g:=5) [2, 23, 5011] (append_prime prime_2 (append_prime prime_23 (append_prime prime_5011 no_primes))) (by decide +kernel)
private theorem prime_636553 : Nat.Prime 636553 :=
  lucas (g:=10) [2, 2, 2, 3, 3, 3, 7, 421] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_3 (append_prime prime_3 (append_prime prime_7 (append_prime prime_421 no_primes)))))))) (by decide +kernel)
private theorem prime_1616009 : Nat.Prime 1616009 :=
  lucas (g:=3) [2, 2, 2, 202001] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_202001 no_primes)))) (by decide +kernel)
private theorem prime_1845539 : Nat.Prime 1845539 :=
  lucas (g:=2) [2, 443, 2083] (append_prime prime_2 (append_prime prime_443 (append_prime prime_2083 no_primes))) (by decide +kernel)
private theorem prime_25070209 : Nat.Prime 25070209 :=
  lucas (g:=11) [2, 2, 2, 2, 2, 2, 2, 3, 65287] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_65287 no_primes))))))))) (by decide +kernel)
private theorem prime_29245501 : Nat.Prime 29245501 :=
  lucas (g:=2) [2, 2, 3, 3, 5, 5, 5, 67, 97] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_3 (append_prime prime_5 (append_prime prime_5 (append_prime prime_5 (append_prime prime_67 (append_prime prime_97 no_primes))))))))) (by decide +kernel)
private theorem prime_33503089 : Nat.Prime 33503089 :=
  lucas (g:=43) [2, 2, 2, 2, 3, 23, 30347] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_23 (append_prime prime_30347 no_primes))))))) (by decide +kernel)
private theorem prime_67757653 : Nat.Prime 67757653 :=
  lucas (g:=2) [2, 2, 3, 3, 349, 5393] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_3 (append_prime prime_349 (append_prime prime_5393 no_primes)))))) (by decide +kernel)
private theorem prime_79184857 : Nat.Prime 79184857 :=
  lucas (g:=5) [2, 2, 2, 3, 19, 173651] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_19 (append_prime prime_173651 no_primes)))))) (by decide +kernel)
private theorem prime_89262853 : Nat.Prime 89262853 :=
  lucas (g:=18) [2, 2, 3, 7, 17, 17, 3677] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_7 (append_prime prime_17 (append_prime prime_17 (append_prime prime_3677 no_primes))))))) (by decide +kernel)
private theorem prime_90612061 : Nat.Prime 90612061 :=
  lucas (g:=10) [2, 2, 3, 5, 7, 11, 11, 1783] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_5 (append_prime prime_7 (append_prime prime_11 (append_prime prime_11 (append_prime prime_1783 no_primes)))))))) (by decide +kernel)
private theorem prime_2528388431 : Nat.Prime 2528388431 :=
  lucas (g:=7) [2, 5, 137, 1845539] (append_prime prime_2 (append_prime prime_5 (append_prime prime_137 (append_prime prime_1845539 no_primes)))) (by decide +kernel)
private theorem prime_18568643701 : Nat.Prime 18568643701 :=
  lucas (g:=2) [2, 2, 3, 5, 5, 431, 143609] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_5 (append_prime prime_5 (append_prime prime_431 (append_prime prime_143609 no_primes))))))) (by decide +kernel)
private theorem prime_23309313817 : Nat.Prime 23309313817 :=
  lucas (g:=5) [2, 2, 2, 3, 601, 1616009] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_601 (append_prime prime_1616009 no_primes)))))) (by decide +kernel)
private theorem prime_23798476081 : Nat.Prime 23798476081 :=
  lucas (g:=22) [2, 2, 2, 2, 3, 3, 3, 5, 457, 24109] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_3 (append_prime prime_3 (append_prime prime_5 (append_prime prime_457 (append_prime prime_24109 no_primes)))))))))) (by decide +kernel)
private theorem prime_24260615233 : Nat.Prime 24260615233 :=
  lucas (g:=11) [2, 2, 2, 2, 2, 2, 3, 7, 2207, 8179] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_7 (append_prime prime_2207 (append_prime prime_8179 no_primes)))))))))) (by decide +kernel)
private theorem prime_72658993681 : Nat.Prime 72658993681 :=
  lucas (g:=11) [2, 2, 2, 2, 3, 3, 3, 5, 7, 13, 313, 1181] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_3 (append_prime prime_3 (append_prime prime_5 (append_prime prime_7 (append_prime prime_13 (append_prime prime_313 (append_prime prime_1181 no_primes)))))))))))) (by decide +kernel)
private theorem prime_82581437821 : Nat.Prime 82581437821 :=
  lucas (g:=2) [2, 2, 3, 5, 7, 853, 230507] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_5 (append_prime prime_7 (append_prime prime_853 (append_prime prime_230507 no_primes))))))) (by decide +kernel)
private theorem prime_91021983517 : Nat.Prime 91021983517 :=
  lucas (g:=2) [2, 2, 3, 3, 2528388431] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_3 (append_prime prime_2528388431 no_primes))))) (by decide +kernel)
private theorem prime_92503881961 : Nat.Prime 92503881961 :=
  lucas (g:=22) [2, 2, 2, 3, 5, 7, 173, 636553] (append_prime prime_2 (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_5 (append_prime prime_7 (append_prime prime_173 (append_prime prime_636553 no_primes)))))))) (by decide +kernel)
private theorem prime_94387857229 : Nat.Prime 94387857229 :=
  lucas (g:=2) [2, 2, 3, 3, 3, 3, 3, 7, 31, 661, 677] (append_prime prime_2 (append_prime prime_2 (append_prime prime_3 (append_prime prime_3 (append_prime prime_3 (append_prime prime_3 (append_prime prime_3 (append_prime prime_7 (append_prime prime_31 (append_prime prime_661 (append_prime prime_677 no_primes))))))))))) (by decide +kernel)
private theorem mark_25070209 : mark 54 25070209 15909027510706528 := make_mark prime_25070209 (by decide +kernel)
private theorem mark_29245501 : mark 54 29245501 812530610524499 := make_mark prime_29245501 (by decide +kernel)
private theorem mark_33503089 : mark 54 33503089 8846892311860932 := make_mark prime_33503089 (by decide +kernel)
private theorem mark_67757653 : mark 57 67757653 103554455695105565 := make_mark prime_67757653 (by decide +kernel)
private theorem mark_79184857 : mark 57 79184857 17668233955276178 := make_mark prime_79184857 (by decide +kernel)
private theorem mark_89262853 : mark 57 89262853 50178414391940161 := make_mark prime_89262853 (by decide +kernel)
private theorem mark_90612061 : mark 57 90612061 132691239709710059 := make_mark prime_90612061 (by decide +kernel)
private theorem mark_18568643701 : mark 73 18568643701 5313060597528950667317 := make_mark prime_18568643701 (by decide +kernel)
private theorem mark_23309313817 : mark 73 23309313817 5313093708424360331330 := make_mark prime_23309313817 (by decide +kernel)
private theorem mark_23798476081 : mark 73 23798476081 1486426942015559751252 := make_mark prime_23798476081 (by decide +kernel)
private theorem mark_24260615233 : mark 73 24260615233 1486452018549268078832 := make_mark prime_24260615233 (by decide +kernel)
private theorem mark_72658993681 : mark 77 72658993681 55524654908263333890332 := make_mark prime_72658993681 (by decide +kernel)
private theorem mark_82581437821 : mark 77 82581437821 55524539885257579456451 := make_mark prime_82581437821 (by decide +kernel)
private theorem mark_91021983517 : mark 77 91021983517 32377274644395456920763 := make_mark prime_91021983517 (by decide +kernel)
private theorem mark_92503881961 : mark 77 92503881961 2578290939478706327630 := make_mark prime_92503881961 (by decide +kernel)
private theorem mark_94387857229 : mark 77 94387857229 32377221268354153755359 := make_mark prime_94387857229 (by decide +kernel)

structure Row where
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  a : ℕ
  b : ℕ
  u : ℕ
  v : ℕ
  m : ℤ

def ValidAt (i j : ℕ) (x : Row) : Prop :=
  mark i x.p x.a ∧ mark i x.q x.b ∧ mark j x.r x.u ∧ mark j x.s x.v ∧
  x.b<x.a ∧ 2^(j/2)*(j+1)^2≤x.a-x.b ∧
  (x.p : ℤ)*x.s-(x.q : ℤ)*x.r=12*(2 : ℤ)^i*x.m

abbrev Valid := ValidAt 57 77

def phase (x : Row) : ℤ := (x.u : ℤ)-x.v-((x.a : ℤ)-x.b)

def Actual (x : Row) : Prop := Valid x ∧ phase x=0

private def first : Row := ⟨67757653,89262853,91021983517,94387857229,103554455695105565,50178414391940161,32377274644395456920763,32377221268354153755359,-1⟩
private theorem valid_first : Valid first :=
  ⟨mark_67757653, mark_89262853, mark_91021983517, mark_94387857229,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def original : Row := ⟨90612061,79184857,72658993681,82581437821,132691239709710059,17668233955276178,55524654908263333890332,55524539885257579456451,1⟩
private theorem valid_original : Valid original :=
  ⟨mark_90612061, mark_79184857, mark_72658993681, mark_82581437821,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def candidate : Row := ⟨67757653,79184857,92503881961,82581437821,103554455695105565,17668233955276178,2578290939478706327630,55524539885257579456451,-1⟩
private theorem valid_candidate : Valid candidate :=
  ⟨mark_67757653, mark_79184857, mark_92503881961, mark_82581437821,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def shiftedFirst : Row := ⟨25070209,33503089,24260615233,23798476081,15909027510706528,8846892311860932,1486452018549268078832,1486426942015559751252,-1⟩
private theorem valid_shiftedFirst : ValidAt 54 73 shiftedFirst :=
  ⟨mark_25070209, mark_33503089, mark_24260615233, mark_23798476081,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def shiftedSecond : Row := ⟨25070209,29245501,23309313817,18568643701,15909027510706528,812530610524499,5313093708424360331330,5313060597528950667317,-1⟩
private theorem valid_shiftedSecond : ValidAt 54 73 shiftedSecond :=
  ⟨mark_25070209, mark_29245501, mark_23309313817, mark_18568643701,by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- Two columns from genuine zero-shift records admit a common signed
label with the original upper denominator primes. Both reconstructed
numerator primes lie in the upper window. The second absolute shift is
a nonzero multiple of the lower period. -/
theorem genuine_columns_admit_false_pair :
    ∃ x y z : Row, Actual x ∧ Actual y ∧ Valid z ∧
      x.p=z.p ∧ x.m=z.m ∧ x.q≠z.q ∧ y.q=z.q ∧ y.s=z.s ∧
      x.a-x.b<z.a-z.b ∧ phase z= -367389*(2 : ℤ)^57 := by
  refine ⟨first,original,candidate,⟨valid_first,by decide +kernel⟩,
    ⟨valid_original,by decide +kernel⟩,valid_candidate,?_⟩
  decide +kernel

/-- A one-period positive error on both lengths passes every relative
logarithmic bit, every numerical prime test, and the shared signed label. -/
theorem positive_common_period_example :
    ∃ x y : Row, ValidAt 54 73 x ∧ ValidAt 54 73 y ∧
      x.p=y.p ∧ x.m=y.m ∧ x.a-x.b<y.a-y.b ∧ x.v<x.u ∧ y.v<y.u ∧
      phase x=(2 : ℤ)^54 ∧ phase y=(2 : ℤ)^54 ∧
      ((y.u : ℤ)-y.v)-((x.u : ℤ)-x.v)=((y.a : ℤ)-y.b)-((x.a : ℤ)-x.b) := by
  refine ⟨shiftedFirst,shiftedSecond,valid_shiftedFirst,valid_shiftedSecond,?_⟩
  decide +kernel

end Erdos1191Stage77Columns

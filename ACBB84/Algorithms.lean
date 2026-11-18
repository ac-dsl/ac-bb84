/-
# BB84's classical post-processing, in plain Lean

The bricks the specification (`AcBB84/Specs.lean`) uses by name. The quantum ones — qubits,
preparing and measuring in the two BB84 bases — are `AcQuantum.Bricks`; these are the classical ones,
ordinary Lean functions:

* **sifting** keeps the positions where Alice's and Bob's bases agree; of those, the ones Bob chose
  for testing are compared in public, and the rest form the raw key. (The vocabulary — sifting,
  bases, test positions — follows `adomasbaliuka/formal-qkd`'s `Sifting.lean`; here the strings have
  a fixed length `n`, so that a quantum system can hold them, and the functions are total.)
* **hashing**: one family serves both privacy amplification and the authentication of Alice's raw
  key, `h_{A,b}(r) = A·r ⊕ b` over GF(2) — strongly universal, and, because the offset `b` is uniform,
  its output is uniform whatever `r` is.
* **finishing**: what Alice and Bob compute from the message they receive.

The protocol is Tomamichel–Leverrier's (arXiv:1506.08458) prepare-and-measure BB84 with error
*detection*: any error on a test position aborts, so no error correction is needed, and Bob checks his
raw key against Alice's with the tag. Its parameters: `n` qubits, a raw key of `m` bits, a final key
of `ℓ` bits, a tag of `t` bits.
-/
import ACQuantum.Qubits
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Range
import Mathlib.Basic.Real.Basic

namespace ACBB84

variable {n m ℓ t : ℕ}

open ACQuantum.BB84 (Bits)

/-! ## Hashing -/

/-- The seed of a hash from `m` bits to `k` bits: a `k × m` matrix and an offset, over GF(2). -/
abbrev Seed (m k : ℕ) := (Fin k → Fin m → Bool) × Bits k

/-! Seeds and messages are held in registers of the quantum model, which asks that they be finite,
with decidable equality and an element. The instances are found once, here, rather than by every
specification that holds one. -/

instance instDecidableEqSeed (m k : ℕ) : DecidableEq (Seed m k) :=
  inferInstanceAs (DecidableEq ((Fin k → Fin m → Bool) × Bits k))
instance instFintypeSeed (m k : ℕ) : Fintype (Seed m k) :=
  inferInstanceAs (Fintype ((Fin k → Fin m → Bool) × Bits k))
instance instNonemptySeed (m k : ℕ) : Nonempty (Seed m k) := ⟨(fun _ _ => false, fun _ => false)⟩

/-- **`h_{A,b}(r) = A·r ⊕ b`**, over GF(2). -/
def hash {m k : ℕ} (s : Seed m k) (r : Bits m) : Bits k :=
  fun j => (List.finRange m).foldl (fun acc i => xor acc (s.1 j i && r i)) (s.2 j)

/-- The offset enters the hash by `xor`: the hash is the offset plus the linear part. -/
theorem hash_eq_xor {m k : ℕ} (s : Seed m k) (r : Bits m) (j : Fin k) :
    hash s r j = xor (s.2 j) (hash (s.1, fun _ => false) r j) := by
  unfold hash
  have : ∀ (l : List (Fin m)) (b : Bool),
      l.foldl (fun acc i => xor acc (s.1 j i && r i)) b =
        xor b (l.foldl (fun acc i => xor acc (s.1 j i && r i)) false) := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons a t ih =>
      intro b
      simp only [List.foldl_cons]
      rw [ih (xor b (s.1 j a && r a)), ih (xor false (s.1 j a && r a)), Bool.false_xor, Bool.xor_assoc]
  exact this _ _

/-- **With a uniform offset the hash is uniform**, whatever it hashes: for fixed matrix and message the
offset determines the output, one to one. (The part of the leftover hash lemma that needs no entropy.) -/
theorem hash_offset_injective {m k : ℕ} (A : Fin k → Fin m → Bool) (r : Bits m) :
    Function.Injective fun b : Bits k => hash (A, b) r := by
  intro b b' h
  funext j
  have h1 := congrFun h j
  simp only at h1
  rw [hash_eq_xor (A, b) r j, hash_eq_xor (A, b') r j] at h1
  simp only at h1
  clear h
  generalize hash (A, fun _ => false) r j = c at h1
  generalize b j = u at h1 ⊢
  generalize b' j = v at h1 ⊢
  cases u <;> cases v <;> cases c <;> simp_all

/-! ### The hash is universal₂

Over GF(2) (`toZ`) the hash is the offset plus the matrix times the input (`toZ_hash`), so two inputs collide exactly
when every row of the matrix kills their difference (`hash_eq_iff`), and half the rows kill a nonzero one
(`card_kills`: flipping the row at a position where it is nonzero toggles it). -/

section universal
variable {k : ℕ}

/-- Bits as the field with two elements. -/
def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

theorem toZ_xor (a b : Bool) : toZ (xor a b) = toZ a + toZ b := by
  cases a <;> cases b <;> decide

theorem toZ_and (a b : Bool) : toZ (a && b) = toZ a * toZ b := by
  cases a <;> cases b <;> decide

theorem toZ_foldl (g : Fin m → Bool) (l : List (Fin m)) (acc : Bool) :
    toZ (l.foldl (fun acc i => xor acc (g i)) acc) = toZ acc + (l.map fun i => toZ (g i)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, ih, toZ_xor, List.map_cons, List.sum_cons]; ring

/-- The hash over GF(2): the offset plus the matrix times the input. -/
theorem toZ_hash (s : Seed m k) (r : Bits m) (j : Fin k) :
    toZ (hash s r j) = toZ (s.2 j) + ∑ i, toZ (s.1 j i) * toZ (r i) := by
  rw [hash, toZ_foldl, Fin.sum_univ_def]
  simp only [toZ_and]

theorem toZ_injective : Function.Injective toZ := by
  intro a b h; cases a <;> cases b <;> simp_all [toZ]


theorem toZ_not (b : Bool) : toZ (!b) = toZ b + 1 := by cases b <;> decide

/-- A row `a` of the matrix maps `d` to zero. -/
abbrev Kills (d : Fin m → ZMod 2) (a : Fin m → Bool) : Prop := ∑ i, toZ (a i) * d i = 0

/-- **Half the rows kill a nonzero `d`**: flipping the row where `d` is nonzero toggles it. -/
theorem card_kills {d : Fin m → ZMod 2} {i₀ : Fin m} (h : d i₀ ≠ 0) :
    2 * (Finset.univ.filter (Kills d)).card = 2 ^ m := by
  have h1 : d i₀ = 1 := by
    generalize d i₀ = c at h ⊢
    fin_cases c
    · exact absurd rfl h
    · rfl
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun a => Function.update a i₀ (!a i₀)
  have hflip : ∀ a, ∑ i, toZ (flip a i) * d i = ∑ i, toZ (a i) * d i + 1 := by
    intro a
    have e : ∀ i, toZ (flip a i) * d i = toZ (a i) * d i + if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [flip, toZ_not, h1]
      · simp [flip, hi]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hinv : ∀ a, flip (flip a) = a := by
    intro a; funext i; by_cases hi : i = i₀ <;> simp [flip, hi]
  have hcard : (Finset.univ.filter (Kills d)).card = (Finset.univ.filter fun a => ¬ Kills d a).card := by
    refine Finset.card_bij (fun a _ => flip a) (fun a ha => ?_) (fun a _ b _ hab => ?_) (fun b hb => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      show ¬ (∑ i, toZ (flip a i) * d i = 0)
      rw [hflip, ha]; decide
    · rw [← hinv a, hab, hinv]
    · refine ⟨flip b, ?_, hinv b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      show ∑ i, toZ (flip b i) * d i = 0
      change ¬ (∑ i, toZ (b i) * d i = 0) at hb
      rw [hflip]
      generalize ∑ i, toZ (b i) * d i = c at hb ⊢
      fin_cases c
      · exact absurd rfl hb
      · rfl
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Bool))) (Kills d)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  omega

/-- Two inputs collide exactly when every row of the matrix kills their difference. -/
theorem hash_eq_iff (s : Seed m k) (x x' : Bits m) :
    hash s x = hash s x' ↔ ∀ j, Kills (fun i => toZ (x i) - toZ (x' i)) (s.1 j) := by
  constructor
  · intro h j
    have := congrArg toZ (congrFun h j)
    rw [toZ_hash, toZ_hash, add_right_inj] at this
    simp only [Kills, mul_sub, Finset.sum_sub_distrib, this, sub_self]
  · intro h; funext j
    apply toZ_injective
    rw [toZ_hash, toZ_hash, add_right_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [Kills, mul_sub] using h j

/-- **The hash is universal₂**: two distinct inputs collide for exactly a `2^{-k}` fraction of the seeds. -/
theorem hash_collisions {x x' : Bits m} (hx : x ≠ x') :
    (Finset.univ.filter fun s : Seed m k => hash s x = hash s x').card * 2 ^ k = Fintype.card (Seed m k) := by
  obtain ⟨i₀, hi⟩ : ∃ i, x i ≠ x' i := Function.ne_iff.mp hx
  have hd : (fun i => toZ (x i) - toZ (x' i)) i₀ ≠ 0 := by
    intro h; exact hi (toZ_injective (sub_eq_zero.mp h))
  have e : (Finset.univ.filter fun s : Seed m k => hash s x = hash s x') =
      Fintype.piFinset (fun _ => Finset.univ.filter (Kills fun i => toZ (x i) - toZ (x' i))) ×ˢ Finset.univ := by
    ext ⟨A, b⟩
    simp [hash_eq_iff, Fintype.mem_piFinset]
  rw [e, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin]
  have hk := card_kills (d := fun i => toZ (x i) - toZ (x' i)) hd
  simp only [Seed, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc _ = (2 * (Finset.univ.filter (Kills fun i => toZ (x i) - toZ (x' i))).card) ^ k * 2 ^ k := by ring
    _ = _ := by rw [hk, ← pow_mul, mul_comm m k]

end universal

/-! ## Sifting -/

/-- Position `i` goes into the raw key: the bases agree, and it is not tested. -/
def sifted (θ θ' T : Bits n) (i : Fin n) : Bool := θ i == θ' i && !T i

/-- Position `i` is compared in public: the bases agree, and it is tested. -/
def tested (θ θ' T : Bits n) (i : Fin n) : Bool := θ i == θ' i && T i

/-- The raw key's positions, in order. -/
def keyPositions (θ θ' T : Bits n) : List (Fin n) := (List.finRange n).filter (sifted θ θ' T)

/-- **The raw key**: the bits at the first `m` sifted positions — `none` if there are fewer. -/
def rawKey (m : ℕ) (x θ θ' T : Bits n) : Option (Bits m) :=
  let ps := keyPositions θ θ' T
  if h : m ≤ ps.length then some fun j => x (ps.get ⟨j, lt_of_lt_of_le j.isLt h⟩) else none

/-- Bob's outcomes, on his test positions only (the rest blanked). -/
def onTests (T y : Bits n) : Bits n := fun i => T i && y i

/-- **The test**: on every tested position, Bob saw what Alice sent. -/
def passes (x yT θ θ' T : Bits n) : Bool :=
  (List.finRange n).all fun i => !tested θ θ' T i || x i == yT i

/-! ## The messages -/

/-- **Bob's message**: his bases, the positions he tests, and his outcomes there. -/
abbrev BobMsg (n : ℕ) := Bits n × Bits n × Bits n

/-- **Alice's message**: her bases, her verdict, the two seeds, and the tag of her raw key. -/
abbrev AliceMsg (n m ℓ t : ℕ) := Bits n × Bool × Seed m ℓ × Seed m t × Bits t

instance instDecidableEqBobMsg (n : ℕ) : DecidableEq (BobMsg n) :=
  inferInstanceAs (DecidableEq (Bits n × Bits n × Bits n))
instance instFintypeBobMsg (n : ℕ) : Fintype (BobMsg n) :=
  inferInstanceAs (Fintype (Bits n × Bits n × Bits n))
instance instNonemptyBobMsg (n : ℕ) : Nonempty (BobMsg n) :=
  ⟨(fun _ => false, fun _ => false, fun _ => false)⟩

instance instDecidableEqAliceMsg (n m ℓ t : ℕ) : DecidableEq (AliceMsg n m ℓ t) :=
  inferInstanceAs (DecidableEq (Bits n × Bool × Seed m ℓ × Seed m t × Bits t))
instance instFintypeAliceMsg (n m ℓ t : ℕ) : Fintype (AliceMsg n m ℓ t) :=
  inferInstanceAs (Fintype (Bits n × Bool × Seed m ℓ × Seed m t × Bits t))
instance instNonemptyAliceMsg (n m ℓ t : ℕ) : Nonempty (AliceMsg n m ℓ t) :=
  ⟨(fun _ => false, false, Classical.ofNonempty, Classical.ofNonempty, fun _ => false)⟩

/-- **Alice finishes**, from Bob's message: her message to Bob, and her key, if she accepts. -/
def aliceFinish (x θ : Bits n) (pa : Seed m ℓ) (au : Seed m t) (b : BobMsg n) :
    AliceMsg n m ℓ t × Option (Bits ℓ) :=
  let (θ', T, yT) := b
  match rawKey m x θ θ' T with
  | some r =>
    if passes x yT θ θ' T then ((θ, true, pa, au, hash au r), some (hash pa r))
    else ((θ, false, pa, au, fun _ => false), none)
  | none => ((θ, false, pa, au, fun _ => false), none)

/-- **Bob finishes**, from Alice's message: his key, if he accepts — Alice accepted, and his raw key
has her tag. -/
def bobFinish (y θ' T : Bits n) (a : AliceMsg n m ℓ t) : Option (Bits ℓ) :=
  let (θ, ok, pa, au, tag) := a
  if ok then
    match rawKey m y θ θ' T with
    | some r => if hash au r == tag then some (hash pa r) else none
    | none => none
  else none

/-! ## Honest runs -/

/-- How often an honest run aborts: the probability, over Alice's and Bob's bases and Bob's test
positions, that fewer than `m` positions are sifted. Nothing else can go wrong when nobody attacks:
every qubit measured in the basis it was prepared in gives the bit it was prepared with. -/
noncomputable def honestAbort (n m : ℕ) : ℝ :=
  ((Finset.univ.filter fun p : Bits n × Bits n × Bits n =>
      (keyPositions p.1 p.2.1 p.2.2).length < m).card : ℝ) / (Fintype.card (Bits n × Bits n × Bits n))

/-! ## An honest run

Nobody attacks, nothing is lost: every qubit measured in the basis it was prepared in gives its bit.
Then the test passes, Bob's raw key is Alice's, and the two finish with the same key — unless fewer
than `m` positions were sifted, which is the only way an honest run aborts (`honestAbort`). -/

/-- Bob measured honestly: where the bases agree, his outcome is Alice's bit. -/
def Honest (x y θ θ' : Bits n) : Prop := ∀ i, θ i = θ' i → y i = x i

theorem passes_of_honest {x y θ θ' T : Bits n} (h : Honest x y θ θ') :
    passes x (onTests T y) θ θ' T = true := by
  simp only [passes, List.all_eq_true, List.mem_finRange, true_implies]
  intro i
  by_cases ht : tested θ θ' T i = true
  · have hb : θ i = θ' i := by simpa [tested] using (Bool.and_eq_true_iff.1 ht).1
    have hT : T i = true := (Bool.and_eq_true_iff.1 ht).2
    simp [onTests, hT, h i hb]
  · simp [ht]

theorem rawKey_honest {x y θ θ' T : Bits n} (h : Honest x y θ θ') (m : ℕ) :
    rawKey m y θ θ' T = rawKey m x θ θ' T := by
  unfold rawKey
  by_cases hm : m ≤ (keyPositions θ θ' T).length
  · simp only [hm, ↓reduceDIte]
    congr 1
    funext j
    have hmem := List.get_mem (keyPositions θ θ' T) ⟨j, lt_of_lt_of_le j.isLt hm⟩
    have hs : sifted θ θ' T ((keyPositions θ θ' T).get ⟨j, lt_of_lt_of_le j.isLt hm⟩) = true := by
      simpa [keyPositions] using (List.mem_filter.1 hmem).2
    exact h _ (by simpa [sifted] using (Bool.and_eq_true_iff.1 hs).1)
  · simp [hm]

/-- **An honest run, finished**: if enough positions are sifted, Alice accepts and Bob gets the key
she gets. -/
theorem honest_keys_agree {x y θ θ' T : Bits n} (hh : Honest x y θ θ') {m ℓ t : ℕ}
    (pa : Seed m ℓ) (au : Seed m t) {r : Bits m} (hr : rawKey m x θ θ' T = some r) :
    let (a, ka) := aliceFinish x θ pa au (θ', T, onTests T y)
    ka = some (hash pa r) ∧ bobFinish y θ' T a = some (hash pa r) := by
  simp only [aliceFinish, hr, passes_of_honest hh, ↓reduceIte, bobFinish, rawKey_honest hh, hr,
    beq_self_eq_true]
  simp

/-- **The only way an honest run aborts**: too few sifted positions. -/
theorem honest_abort_iff {x y θ θ' T : Bits n} (hh : Honest x y θ θ') {m ℓ t : ℕ}
    (pa : Seed m ℓ) (au : Seed m t) :
    (aliceFinish x θ pa au (θ', T, onTests T y)).2 = none ↔ rawKey m x θ θ' T = none := by
  unfold aliceFinish
  cases hr : rawKey m x θ θ' T with
  | none => simp [hr]
  | some r => simp [hr, passes_of_honest hh]

end ACBB84

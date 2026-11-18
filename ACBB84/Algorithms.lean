/-
# BB84's classical post-processing, in plain Lean

The bricks the specification (`AcBB84/Specs.lean`) uses by name. The quantum ones — qubits,
preparing and measuring in the two BB84 bases — are `AcQuantum.Bricks`; these are the classical ones,
ordinary Lean functions:

* **sifting** keeps the first `m + k` positions where Alice's and Bob's bases agree; of those, a uniformly
  chosen `k` are tested, and the rest form the raw key. (The vocabulary — sifting,
  bases, test positions — follows `adomasbaliuka/formal-qkd`'s `Sifting.lean`; here the strings have
  a fixed length `n`, so that a quantum system can hold them, and the functions are total.)
* **hashing**: one family serves both privacy amplification and the authentication of Alice's raw
  key, `h_{A,b}(r) = A·r ⊕ b` over GF(2) — strongly universal, and, because the offset `b` is uniform,
  its output is uniform whatever `r` is.
* **finishing**: what Alice and Bob compute from the messages they receive: Bob sends his bases, Alice
  answers with hers, the test set, her test bits, the seeds and a tag, and Bob returns his verdict.

The protocol is Tomamichel–Leverrier's (arXiv:1506.08458) prepare-and-measure BB84 with error
*detection*: any error on a test position aborts, so no error correction is needed, and Bob checks his
raw key against Alice's with the tag. Its parameters: `n` qubits, `k` tests, a raw key of `m` bits, a final
key of `ℓ` bits, a tag of `t` bits.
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

/-! ## Sifting and testing (TL17 §7, Table 5)

Alice keeps the first `m + k` positions where the bases agree (`sift`), tests a uniformly chosen `k` of them
(`testIdx`), and keeps the other `m` as the raw key (`keyIdx`). The test set indexes the sifted positions, so it is
drawn once the bases are known: by Alice, after Bob's bases arrive. -/

/-- A test set: `k` of the `m + k` sifted positions. -/
abbrev TestSet (m k : ℕ) := {π : Finset (Fin (m + k)) // π.card = k}

instance instNonemptyTestSet (m k : ℕ) : Nonempty (TestSet m k) :=
  ⟨⟨Finset.univ.map (Fin.natAddEmb m), by simp⟩⟩

/-- The test positions, in order. -/
def testIdx {m k : ℕ} (π : TestSet m k) : Fin k → Fin (m + k) := π.1.orderEmbOfFin π.2

/-- The raw key's positions, in order: the sifted positions not tested. -/
def keyIdx {m k : ℕ} (π : TestSet m k) : Fin m → Fin (m + k) :=
  (π.1ᶜ).orderEmbOfFin (by rw [Finset.card_compl, π.2, Fintype.card_fin]; omega)

/-- The positions where the bases agree, in order. -/
def agree (θ θ' : Bits n) : List (Fin n) := (List.finRange n).filter fun i => θ i == θ' i

/-- **Sifting**: the first `m + k` positions where the bases agree, `none` if there are fewer. -/
def sift (m k : ℕ) (θ θ' : Bits n) : Option (Fin (m + k) → Fin n) :=
  let ps := agree θ θ'
  if h : m + k ≤ ps.length then some fun j => ps.get ⟨j, lt_of_lt_of_le j.isLt h⟩ else none

/-- The raw key read from `z`: its bits at the key positions. -/
def rawKey {m k : ℕ} (z : Bits n) (s : Fin (m + k) → Fin n) (π : TestSet m k) : Bits m := fun j => z (s (keyIdx π j))

/-- The test bits read from `z`. -/
def testBits {m k : ℕ} (z : Bits n) (s : Fin (m + k) → Fin n) (π : TestSet m k) : Bits k :=
  fun j => z (s (testIdx π j))

/-- A sifted position's bases agree. -/
theorem sift_agree {m k : ℕ} {θ θ' : Bits n} {s : Fin (m + k) → Fin n} (h : sift m k θ θ' = some s) (j) :
    θ (s j) = θ' (s j) := by
  dsimp only [sift] at h
  split_ifs at h with hl
  cases h
  have hmem := List.get_mem (agree θ θ') ⟨j, lt_of_lt_of_le j.isLt hl⟩
  simpa [agree] using (List.mem_filter.1 hmem).2

/-! ## The messages -/

/-- **Bob's message**: his bases (he has measured). -/
abbrev BobMsg (n : ℕ) := Bits n

/-- **Alice's message**: her bases, the test set, her bits there, the two seeds, and the tag of her raw key. -/
abbrev AliceMsg (n m k ℓ t : ℕ) := Bits n × TestSet m k × Bits k × Seed m ℓ × Seed m t × Bits t

instance instNonemptyAliceMsg (n m k ℓ t : ℕ) : Nonempty (AliceMsg n m k ℓ t) :=
  ⟨(fun _ => false, Classical.ofNonempty, fun _ => false, Classical.ofNonempty, Classical.ofNonempty,
    fun _ => false)⟩

/-- **Alice answers Bob's bases**: her message, the test bits and tag read from her bits. -/
def aliceMsg {m k ℓ t : ℕ} (x θ : Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' : BobMsg n) :
    AliceMsg n m k ℓ t :=
  match sift m k θ θ' with
  | some s => (θ, π, testBits x s π, pa, au, hash au (rawKey x s π))
  | none => (θ, π, fun _ => false, pa, au, fun _ => false)

/-- **Alice's key**, should Bob accept: the hash of her raw key, `none` if too few positions are sifted. -/
def aliceKey {m k ℓ : ℕ} (x θ : Bits n) (π : TestSet m k) (pa : Seed m ℓ) (θ' : BobMsg n) : Option (Bits ℓ) :=
  (sift m k θ θ').map fun s => hash pa (rawKey x s π)

/-- **Bob finishes**, from Alice's message: his verdict (her test bits are his and her tag is his raw key's), and
his key if he accepts. -/
def bobFinish {m k ℓ t : ℕ} (y θ' : Bits n) (a : AliceMsg n m k ℓ t) : Bool × Option (Bits ℓ) :=
  let (θ, π, v, pa, au, tag) := a
  match sift m k θ θ' with
  | some s =>
    if testBits y s π = v ∧ hash au (rawKey y s π) = tag then (true, some (hash pa (rawKey y s π)))
    else (false, none)
  | none => (false, none)

/-! ## Honest runs -/

/-- How often an honest run aborts: the probability, over Alice's and Bob's bases, that fewer than `m + k`
positions are sifted. Nothing else can go wrong when nobody attacks: every qubit measured in the basis it was
prepared in gives the bit it was prepared with. -/
noncomputable def honestAbort (n m k : ℕ) : ℝ :=
  ((Finset.univ.filter fun p : Bits n × Bits n => (agree p.1 p.2).length < m + k).card : ℝ) /
    (Fintype.card (Bits n × Bits n))

/-- Bob measured honestly: where the bases agree, his outcome is Alice's bit. -/
def Honest (x y θ θ' : Bits n) : Prop := ∀ i, θ i = θ' i → y i = x i

theorem honest_on_sifted {x y θ θ' : Bits n} (h : Honest x y θ θ') {m k : ℕ} {s : Fin (m + k) → Fin n}
    (hs : sift m k θ θ' = some s) (π : TestSet m k) :
    testBits y s π = testBits x s π ∧ rawKey y s π = rawKey x s π :=
  ⟨funext fun _ => h _ (sift_agree hs _), funext fun _ => h _ (sift_agree hs _)⟩

/-- **An honest run, finished**: if enough positions are sifted, Bob accepts and gets the key Alice gets. -/
theorem honest_keys_agree {x y θ θ' : Bits n} (hh : Honest x y θ θ') {m k ℓ t : ℕ} (π : TestSet m k)
    (pa : Seed m ℓ) (au : Seed m t) {s : Fin (m + k) → Fin n} (hs : sift m k θ θ' = some s) :
    aliceKey x θ π pa θ' = some (hash pa (rawKey x s π)) ∧
      bobFinish y θ' (aliceMsg x θ π pa au θ') = (true, some (hash pa (rawKey x s π))) := by
  obtain ⟨ht, hr⟩ := honest_on_sifted hh hs π
  simp [aliceKey, aliceMsg, bobFinish, hs, ht, hr]

/-- **The only way an honest run aborts**: too few sifted positions. -/
theorem honest_abort_iff {x y θ θ' : Bits n} (hh : Honest x y θ θ') {m k ℓ t : ℕ} (π : TestSet m k)
    (pa : Seed m ℓ) (au : Seed m t) :
    (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = false ↔ sift m k θ θ' = none := by
  cases hs : sift m k θ θ' with
  | none => simp [aliceMsg, bobFinish, hs]
  | some s => simp [(honest_keys_agree hh π pa au hs).2]

end ACBB84
